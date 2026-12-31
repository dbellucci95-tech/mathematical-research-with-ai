import IsingPath
import IsingVIAuxClock
import IsingVIAuxDraw
import IsingVIAuxMix
import IsingVIAuxRayleigh
import IsingVariance

/-! An interval renewal equation for the joint attempt count and terminal
state. It determines the scheduled law on nonnegative times alone. -/
noncomputable section
namespace SCVI.Clock
open Kinetic Kinetic.Uniform Kinetic.Layer.TV Ising Finset
open scoped Classical
variable {n : ℕ} [NeZero n]

def IntegralOn (f : ℝ → ℝ) (t a : ℝ) :=
  ∃ F : ℝ → ℝ, (∀ s ∈ Set.Icc 0 t, HasDerivWithinAt F (f s) (Set.Icc 0 t) s) ∧ F t - F 0 = a

theorem IntegralOn.unique {f g : ℝ → ℝ} {t a b : ℝ} (ht : 0 ≤ t)
    (e : Set.EqOn f g (Set.Icc 0 t)) (u : IntegralOn f t a) (v : IntegralOn g t b) : a = b := by
  obtain ⟨F,u,rfl⟩ := u
  obtain ⟨G,v,rfl⟩ := v
  have H (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      HasDerivWithinAt (fun x => F x - G x) ((fun _ => (0:ℝ)) s) (Set.Icc 0 t) s := by
    simpa [e hs] using (u s hs).sub (v s hs)
  have E := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le H (C:=0) (by simp)
    (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  simp only [zero_mul] at E
  have := norm_eq_zero.mp (le_antisymm E (norm_nonneg _))
  linarith

abbrev JointLaw (n : ℕ) := ℕ → ℝ → X n → X n → ℝ

/-- K(s,x,z) is the joint first-arrival density at s with post-attempt state z. -/
def RenewalLaw (u : ℝ) (K : ℝ → X n → X n → ℝ) (L : JointLaw n) :=
  (∀ t, 0 ≤ t → ∀ x y, L 0 t x y = tail u t * (1:MatR n) x y) ∧
  ∀ j t, 0 ≤ t → ∀ x y, IntegralOn
    (fun s => ∑ z, K s x z * L j (t-s) z y) t (L (j+1) t x y)

omit [NeZero n] in
theorem RenewalLaw.unique {u : ℝ} {K : ℝ → X n → X n → ℝ} {L R : JointLaw n}
    (l : RenewalLaw u K L) (r : RenewalLaw u K R)
    (j : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : X n) : L j t x y = R j t x y := by
  induction j generalizing t x with
  | zero => rw [l.1 _ ht,r.1 _ ht]
  | succ j ih =>
    refine IntegralOn.unique ht ?_ (l.2 j _ ht x y) (r.2 j _ ht x y)
    intro s hs
    exact sum_congr rfl fun z _ => by rw [ih _ (sub_nonneg.mpr hs.2) z]

def arrivals (r : Rates) (w : Fin n → ℝ) (c s : ℝ) (x y : X n) :=
  ∑ i, joint (fun j => c*w j) i s * proposed r c i x y

omit [NeZero n] in
theorem effective_rate (w : Fin n → ℝ) (c : ℝ) :
    totalRate (fun i => c*w i) = c * totalRate w := by simp [totalRate,mul_sum]

theorem arrival_factor (r : Rates) (w : Fin n → ℝ) (h : ∀ i, 0 < w i)
    (c : ℝ) (hc : 0 < c) (s : ℝ) (x y : X n) :
    arrivals r w c s x y = density (c*totalRate w) s * oneStep r w c x y := by
  simp only [arrivals,oneStep,Matrix.of_apply,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [first_mark _ (fun j => mul_pos hc (h j)),mark,mark,effective_rate]
  field_simp [(total_pos h).ne']
  ring

def solution (r : Rates) (w : Fin n → ℝ) (c : ℝ) : JointLaw n :=
  fun j t x y => events (c*totalRate w) t j * (oneStep r w c ^ j) x y

theorem solution_law (r : Rates) (w : Fin n → ℝ) (h : ∀ i, 0 < w i)
    (c : ℝ) (hc : 0 < c) :
    RenewalLaw (c*totalRate w) (arrivals r w c) (solution r w c) := by
  constructor
  · intro t _ x y
    simp [solution,SCVI.Clock.none]
  intro j t _ x y
  let P := oneStep r w c
  let u := c * totalRate w
  obtain ⟨F,d,e⟩ := renewal u t j
  refine ⟨fun s => F s * (P ^ (j+1)) x y,fun s _ => ?_,?_⟩
  · have eq : (∑ z, arrivals r w c s x z * solution r w c j (t-s) z y) =
        density u s * events u (t-s) j * (P ^ (j+1)) x y := by
      rw [pow_succ',Matrix.mul_apply,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [arrival_factor r w h c hc]
      unfold solution P u
      ring
    dsimp only
    rw [eq]
    exact ((d s).mul_const _).hasDerivWithinAt
  · rw [← sub_mul,e]
    rfl

theorem solution_mass (r : Rates) (w : Fin n → ℝ) (h : ∀ i, 0 < w i)
    (c : ℝ) (d : dominates r n c) (j : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : X n) :
    (∀ y, 0 ≤ solution r w c j t x y) ∧
    ∑ y, solution r w c j t x y = events (c*totalRate w) t j := by
  have st := markov_pow (step_law r w h c d) j
  exact ⟨fun y => mul_nonneg ((events_law _ _ (mul_pos d.1 (total_pos h)).le ht).1 j)
    (st.1 x y), by simp only [solution,← mul_sum,st.2,mul_one]⟩

theorem sampled_law (r : Rates) (w : Fin n → ℝ) (h : ∀ i, 0 < w i)
    (c : ℝ) (d : dominates r n c) (L : JointLaw n)
    (a : RenewalLaw (c*totalRate w) (arrivals r w c) L)
    (t : ℝ) (ht : 0 ≤ t) (x y : X n) :
    HasSum (fun j => L j t x y) (sample r w t x y) := by
  have e := fun j => a.unique (solution_law r w h c d.1) j t ht x y
  simp only [e]
  exact scheduled r w h c d.1 t x y

/-- At each scheduled boundary restart the independent races at the new
rates conditional on the current state. Compose the resulting kernels.
The deterministic readout may depend on the initial state. -/
theorem scheduled_history {A Y : Type} (r : Rates) (w : A → Fin n → ℝ)
    (h : ∀ a i, 0 < w a i) (c : A → ℝ) (d : ∀ a, dominates r n (c a))
    (L : A → JointLaw n)
    (law : ∀ a, RenewalLaw (c a * totalRate (w a)) (arrivals r (w a) (c a)) (L a))
    (t : A → ℝ) (ht : ∀ a, 0 ≤ t a) (word : List A) (x : X n)
    (f : X n → (Fin word.length → X n) → Y) :
    SCV.Path.readout (f x)
      (SCV.Path.mass (fun a z y => ∑' j, L a j (t a) z y) word x) =
    SCV.Path.readout (f x)
      (SCV.Path.mass (fun a => sample r (w a) (t a)) word x) := by
  have e : (fun a z y => ∑' j, L a j (t a) z y) =
      fun a => sample r (w a) (t a) := by
    funext a z y
    exact (sampled_law _ _ (h a) _ (d a) _ (law a) _ (ht a) z y).tsum_eq
  rw [e]

/-- If the baseline attempt frequency is b in physical time, a scheduled
dimensionless interval t is implemented by waiting t/b. -/
theorem physical_units (r : Rates) (w : Fin n → ℝ) (b t : ℝ) (hb : 0 < b) :
    sample r (fun i => b*w i) (t/b) = sample r w t := by
  have E : Matrix.of (Q r (fun i => b*w i)) = b • Matrix.of (Q r w) := by
    apply Matrix.ext
    intro x y
    simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Q]
    split <;> simp [mul_neg,mul_sum,mul_ite,mul_assoc]
  simp only [sample,E,smul_smul,div_mul_cancel₀ _ hb.ne']

theorem menu_rates :
    totalRate (fun _ : Fin 6 => 1) = 6 ∧
    totalRate (clock (0 : Fin 6) 11) = 17 ∧
    totalRate (clock (1 : Fin 6) 11) = 17 := by
  have E (i j : Fin 6) : clock i 11 j = 1 + if j=i then 11 else 0 := by
    unfold clock
    split <;> simp
  norm_num [totalRate,E,sum_add_distrib]

end SCVI.Clock
end

/-! Euclidean coordinates, the simplex tangent and its Fisher quadratic form. -/
noncomputable section
namespace SCVI.Design
open SCV.Design Finset
open scoped Classical RealInnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]
variable {Ω W : Type} {Y : W → Type} [Fintype Ω] [Fintype W] [∀ w, Fintype (Y w)]

theorem value_expand (A : Matrix D D ℝ) (v : V D) :
    value A v = ∑ i, ∑ j, v i * A i j * v j := by
  rw [value,EuclideanSpace.inner_eq_star_dotProduct,Matrix.piLp_equiv_toEuclideanLin_apply,
    star_trivial]
  simp [Matrix.mulVec,dotProduct,mul_sum,mul_assoc]

theorem gram (B : D → Ω → ℝ) (p : Ω → ℝ) (v : V D) :
    value (Matrix.of fun i j => ∑ x, p x * (B i x * B j x)) v =
      ∑ x, p x * (∑ i, v i * B i x)^2 := by
  simp only [value_expand,Matrix.of_apply,sq,mul_sum,sum_mul]
  simp only [sum_comm (β:=ℝ) (s:=(univ : Finset D)) (t:=(univ : Finset Ω))]
  refine sum_congr rfl fun x _ => ?_
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun j _ => ?_
  ring

def direction (B : D → Ω → ℝ) (v : V D) (x : Ω) := ∑ i, v i * B i x

def frame (B : D → Ω → ℝ) :=
  (∀ i, ∑ x, B i x = 0) ∧ (∀ i j, ∑ x, B i x * B j x = if i=j then 1 else 0)

theorem tangent {B : D → Ω → ℝ} (h : frame B) (v : V D) :
    (∑ x, direction B v x) = 0 ∧ (∑ x, (direction B v x)^2) = ‖v‖^2 := by
  constructor
  · unfold direction
    rw [sum_comm]
    simp [← mul_sum,h.1]
  have e := gram B (fun _ => 1) v
  have E : (Matrix.of fun i j => ∑ x, 1 * (B i x * B j x)) = (1:Matrix D D ℝ) := by
    ext i j
    simp only [Matrix.of_apply,one_mul,h.2,Matrix.one_apply]
  rw [E] at e
  have u : Matrix.toEuclideanLin (1 : Matrix D D ℝ) v = v := by
    rw [Matrix.toEuclideanLin_apply,Matrix.one_mulVec,Equiv.symm_apply_apply]
  simpa only [one_mul,direction,value,u,real_inner_self_eq_norm_sq] using e.symm

omit [DecidableEq D] in
theorem likelihood_direction (B : D → Ω → ℝ) (v : V D) (g : Ω → ℝ) :
    likelihood (direction B v) g = ∑ i, v i * likelihood (B i) g := by
  simp only [likelihood,direction,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem quadratic (μ : Ω → ℝ) (B : D → Ω → ℝ) (q : W → ℝ)
    (f : ∀ w, Y w → Ω → ℝ) (v : V D) :
    value (info μ B q f) v =
      ∑ w, q w * ∑ y, (likelihood (direction B v) (f w y))^2 / likelihood μ (f w y) := by
  let G (i : D) (a : Sigma Y) := likelihood (B i) (f a.1 a.2)
  let p (a : Sigma Y) := q a.1 / likelihood μ (f a.1 a.2)
  have e : info μ B q f = Matrix.of fun i j => ∑ a, p a * (G i a * G j a) := by
    ext i j
    simp only [info,Matrix.of_apply,Fintype.sum_sigma,p,G,mul_sum]
    refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
    ring
  rw [e,gram,Fintype.sum_sigma]
  simp only [p,G,mul_sum,likelihood_direction]
  refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
  ring

theorem nonnegative (μ : Ω → ℝ) (B : D → Ω → ℝ) (q : W → ℝ) (hq : ∀ w, 0 ≤ q w)
    (f : ∀ w, Y w → Ω → ℝ) (pos : ∀ w y, 0 < likelihood μ (f w y)) (v : V D) :
    0 ≤ value (info μ B q f) v := by
  rw [quadratic]
  exact sum_nonneg fun w _ => mul_nonneg (hq w)
    (sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (pos w y).le)

open Filter Topology

theorem interior (μ : Ω → ℝ) (pos : ∀ x, 0 < μ x) (total : ∑ x, μ x = 1)
    {B : D → Ω → ℝ} (h : frame B) (v : V D) :
    ∀ᶠ t : ℝ in 𝓝 0, (∀ x, 0 < μ x + t * direction B v x) ∧
      (∑ x, (μ x + t * direction B v x)) = 1 := by
  have E (x) : ∀ᶠ t : ℝ in 𝓝 0, 0 < μ x + t * direction B v x := by
    have H : Tendsto (fun t : ℝ => μ x + t * direction B v x) (𝓝 0) (𝓝 (μ x)) := by
      simpa using (((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).mul_const
        (direction B v x)).const_add (μ x))
    exact H.eventually (eventually_gt_nhds (pos x))
  filter_upwards [Filter.eventually_all.mpr E] with t ht
  exact ⟨ht,by simp only [sum_add_distrib,← mul_sum,(tangent h v).1,total,mul_zero,add_zero]⟩

end SCVI.Design
end


/-! All histories, with varying lengths, including the initial count. -/
noncomputable section
namespace SCVI.Design
open Ising Kinetic Kinetic.Layer SCV.Design SCV.Path Finset
open scoped Classical
variable {n : ℕ} [NeZero n]

structure Setting (n : ℕ) where
  w : Fin n → ℝ
  t : ℝ
  hw : ∀ i, 0 < w i
  ht : 0 < t

abbrev Readings (p : List (Setting n)) := Fin (p.length+1) → Fin (n+1)

def encode : (p : List (Setting n)) → Readings p → List ((Fin n → ℝ) × ℝ × Fin (n+1))
  | [], _ => []
  | a::p, v => (a.w,a.t,(Fin.tail v) (0 : Fin (p.length+1)))::encode p (Fin.tail v)

omit [NeZero n] in
theorem encoded_valid (p : List (Setting n)) (v : Readings p) :
    valid (encode p v) := by
  induction p with
  | nil => simp [valid,encode]
  | cons a p ih =>
    intro s hs
    rw [encode,List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨a.hw,a.ht⟩
    · exact ih _ s hs

def history (r : Rates) (p : List (Setting n)) (v : Readings p) :=
  hist r (v 0) (encode p v)

def record : (p : List (Setting n)) → X n → (Fin p.length → X n) → Readings p
  | [], x, _ => fun _ => countUp x
  | _::p, x, z => Fin.cons (countUp x) (record p (z (0 : Fin (p.length+1))) (Fin.tail z))

def transition (r : Rates) (a : Setting n) := sample r a.w a.t

theorem stoch (r : Rates) : Stochastic (transition (n:=n) r) := by
  intro a x
  have H := sample_stochastic r a.w (fun i => (a.hw i).le) a.t a.ht.le
  exact ⟨H.1 x,H.2 x⟩

theorem history_path (r : Rates) (p : List (Setting n)) (v : Readings p) (x : X n) :
    history r p v x = SCV.Path.readout (record p x) (SCV.Path.mass (transition r) p x) v := by
  induction p generalizing x with
  | nil =>
    have e : (fun _ : Fin 1 => countUp x) = v ↔ countUp x = v 0 := by
      exact ⟨fun h => congrFun h 0,fun h => funext fun i => h.trans
        (congrArg v (Subsingleton.elim 0 i))⟩
    simp [history,hist,encode,record,SCV.Path.readout,SCV.Path.mass,e]
  | cons a p ih =>
    have e (k : Fin (n+1)) (u : Readings p) :
        (Fin.cons k u : Readings (a::p)) = v ↔ k = v 0 ∧ u = Fin.tail v := by
      conv => lhs; rhs; rw [← Fin.cons_self_tail v]
      exact Fin.cons_inj
    rw [SCV.Path.readout]
    erw [split_sum (X:=X n) (n:=p.length)]
    have H : history r (a::p) v x =
        if countUp x = v 0 then ∑ y, transition r a x y * history r p (Fin.tail v) y else 0 := by
      simp only [history,encode,hist,transition]
    rw [H]
    by_cases h : countUp x = v 0
    · simp only [record,SCV.Path.mass,Fin.cons_zero,Fin.tail_cons,e,h,if_true,true_and]
      refine sum_congr rfl fun y _ => ?_
      rw [ih,SCV.Path.readout,mul_sum]
      simp only [mul_ite,mul_zero]
    · simp only [record,SCV.Path.mass,Fin.cons_zero,Fin.tail_cons,e,h,if_false,false_and,sum_const_zero]

theorem projected_sum {Ω Z : Type} [Fintype Ω] [Fintype Z] (f : Ω → Z) (p : Ω → ℝ) :
    ∑ y, SCV.Path.readout f p y = ∑ z, p z := by
  unfold SCV.Path.readout
  rw [sum_comm]
  simp

theorem history_sum (r : Rates) (p : List (Setting n)) (x : X n) :
    (∑ v, history r p v x) = 1 := by
  simp only [history_path]
  rw [projected_sum,mass_sum (stoch r)]

theorem likelihood_sum (r : Rates) (p : List (Setting n)) (μ : X n → ℝ) :
    (∑ v, likelihood μ (history r p v)) = ∑ x, μ x := by
  unfold likelihood
  rw [sum_comm]
  simp [← mul_sum,history_sum]

theorem positive (r : Rates) (p : List (Setting n)) (μ : X n → ℝ)
    (pos : ∀ x, 0 < μ x) (v : Readings p) : 0 < likelihood μ (history r p v) :=
  positive_outcome r _ _ (encoded_valid p v) μ pos

theorem centered (r : Rates) (p : List (Setting n)) (μ h : X n → ℝ)
    (pos : ∀ x, 0 < μ x) (zero : ∑ x, h x = 0) :
    (∑ v, likelihood μ (history r p v) * score μ h (history r p v)) = 0 := by
  rw [← zero,← likelihood_sum r p]
  refine sum_congr rfl fun v _ => ?_
  rw [score_eq _ _ _ (positive r p μ pos v)]
  field_simp [(positive r p μ pos v).ne']

variable {D W : Type} [Fintype W]

theorem history_fisher (r : Rates) (p : W → List (Setting n))
    (μ : X n → ℝ) (pos : ∀ x, 0 < μ x) (B : D → X n → ℝ) (q : W → ℝ) (i j : D) :
    info (Y:=fun w => Readings (p w)) μ B q (fun w => history r (p w)) i j =
      ∑ w, q w * ∑ v, likelihood μ (history r (p w) v) *
        score μ (B i) (history r (p w) v) * score μ (B j) (history r (p w) v) :=
  covariance _ _ _ _ (fun w => positive r (p w) μ pos) i j

end SCVI.Design
end


/-! A rational orthonormal basis for the six-spin tangent space. -/
noncomputable section
namespace SCVI.Design
open Ising SCV.Design Finset
open scoped Classical

def basis64 (i : Fin 63) (x : Fin 64) : ℝ :=
  Fin.cases (-1/8) (fun j => (if i=j then 1 else 0)-1/72) x

theorem at_zero (i : Fin 63) : basis64 i 0 = -1/8 := rfl
theorem at_next (i k : Fin 63) :
    basis64 i k.succ = (if i=k then 1 else 0)-1/72 := rfl

theorem basis64_frame : frame basis64 := by
  constructor
  · intro i
    rw [Fin.sum_univ_succ]
    norm_num [at_zero,at_next,sum_sub_distrib]
  intro i j
  have E (k : Fin 63) : basis64 i k.succ * basis64 j k.succ =
        (if i=k then (if j=k then 1 else 0) else 0) -
        (if i=k then 1/72 else 0) - (if j=k then 1/72 else 0) + 1/5184 := by
    rw [at_next,at_next]
    split_ifs <;> norm_num
  rw [Fin.sum_univ_succ]
  simp only [at_zero,E,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,mem_univ,if_true]
  by_cases e : i=j
  · norm_num [e]
  · norm_num [e,Ne.symm e]

theorem basis64_spans (h : Fin 64 → ℝ) (zero : ∑ x, h x = 0) :
    ∃ v, direction basis64 v = h := by
  let v : V (Fin 63) :=
    (WithLp.equiv 2 (Fin 63 → ℝ)).symm (fun i => h i.succ - h 0/9)
  have vsum : (∑ i, v i) = -8*h 0 := by
    rw [Fin.sum_univ_succ] at zero
    change (∑ i : Fin 63, (h i.succ - h 0/9)) = _
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    linarith
  refine ⟨v,funext fun x => ?_⟩
  cases x using Fin.cases with
  | zero =>
    simp only [direction,at_zero,← sum_mul,vsum]
    ring
  | succ k =>
    simp only [direction,at_next,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
      sum_ite_eq',mem_univ,if_true,← sum_mul,vsum]
    change h k.succ-h 0/9 - _ = _
    ring

def indexing : X 6 ≃ Fin 64 := Fintype.equivFinOfCardEq (by simp [X,Fintype.card_fun])
def sixB (i : Fin 63) (x : X 6) := basis64 i (indexing x)
def uniform6 (_ : X 6) := (1:ℝ)/64

theorem uniform6_law : (∀ x, 0 < uniform6 x) ∧ (∑ x, uniform6 x) = 1 := by
  norm_num [uniform6,X,Fintype.card_fun]

theorem sixB_frame : frame sixB := by
  constructor
  · intro i
    exact (indexing.sum_comp (basis64 i)).trans (basis64_frame.1 i)
  · intro i j
    exact (indexing.sum_comp (fun x => basis64 i x * basis64 j x)).trans (basis64_frame.2 i j)

theorem sixB_spans (h : X 6 → ℝ) (zero : ∑ x, h x = 0) :
    ∃ v, direction sixB v = h := by
  obtain ⟨v,e⟩ := basis64_spans (fun x => h (indexing.symm x)) ((indexing.symm.sum_comp h).trans zero)
  refine ⟨v,funext fun x => ?_⟩
  change direction basis64 v (indexing x) = _
  simp only [e,indexing.symm_apply_apply]

variable {W : Type} [Fintype W]

theorem six_quadratic (r : Kinetic.Rates) (p : W → List (Setting 6)) (q : W → ℝ)
    (v : V (Fin 63)) : value
      (info (Y:=fun w => Readings (p w)) uniform6 sixB q (fun w => history r (p w))) v =
    ∑ w, q w * ∑ y, (likelihood (direction sixB v) (history r (p w) y))^2 /
        likelihood uniform6 (history r (p w) y) := quadratic _ _ _ _ _

end SCVI.Design
end


/-! Lower bound after any fixed finite observation channel, and an empirical
upper bound in the direct experiment under the two-shot marginal condition. -/
noncomputable section
namespace SCVI.Risk
open Ising SCV.Stat SCV.Stat.Calibration Finset
open scoped Classical
variable {n k : ℕ} {Y Ω : Type} [Fintype Y] [Fintype Ω]

def tvLoss (p g : Y → ℝ) := (∑ y, |p y - g y|)/2

theorem lower_full (g : (Fin k → X (n+1)) → X (n+1) → ℝ) :
    ∃ p : X (n+1) → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1 ∧
      floorRisk (X n) k ≤ ∑ x, (∏ j, p (x j)) * tvLoss p (g x) := by
  let e := spinEquiv n
  let E := Equiv.arrowCongr (Equiv.refl (Fin k)) e
  obtain ⟨b,h⟩ := direct_sampling
    (D:=X n) (k:=k) (fun (_ : Unit) x y => g (E x) (e y))
    (fun _ => 1) (fun _ => zero_le_one) (by simp)
  let p := fun y => secret b (e.symm y)
  have carry (x) : p (e x) = secret b x := by simp [p]
  refine ⟨p,fun y => (secret_law b).1 _,?_,?_⟩
  · rw [← e.sum_comp p]
    simpa only [carry] using (secret_law b).2
  rw [product_risk] at h
  simp only [Fintype.sum_unique,one_mul] at h
  refine h.trans_eq (Fintype.sum_equiv E _ _ fun x => ?_)
  have eq (j : Fin k) : E x j = e (x j) := rfl
  unfold tvLoss
  rw [← e.sum_comp (fun y => |p y - g (E x) y|)]
  simp only [eq,carry]

/-- A fixed channel may include adaptive processing and finite estimator
randomness. Only the data law depends on the unknown p. -/
theorem lower_channel (K : (Fin k → X (n+1)) → Ω → ℝ)
    (nn : ∀ x z, 0 ≤ K x z) (norm : ∀ x, ∑ z, K x z = 1) (g : Ω → X (n+1) → ℝ) :
    ∃ p : X (n+1) → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1 ∧
      floorRisk (X n) k ≤ ∑ x, (∏ j, p (x j)) * ∑ z, K x z * tvLoss p (g z) := by
  obtain ⟨p,u,v,h⟩ := lower_full (fun x y => ∑ z, K x z * g z y)
  refine ⟨p,u,v,h.trans (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => u _))⟩
  have triangle (y : X (n+1)) :
      |p y - ∑ z, K x z * g z y| ≤ ∑ z, K x z * |p y - g z y| := by
    have e : p y - ∑ z, K x z * g z y = ∑ z, K x z * (p y - g z y) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,norm,one_mul]
    rw [e]
    simpa only [abs_mul,abs_of_nonneg (nn x _)] using
      abs_sum_le_sum_abs (fun z => K x z * (p y - g z y)) univ
  have q := sum_le_sum (s:=univ) (fun y _ => triangle y)
  rw [sum_comm] at q
  refine (div_le_div_of_nonneg_right q (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  simp only [tvLoss,← mul_sum,mul_div_assoc,Finset.sum_div]

/-- All real positive error targets. The empirical estimate uses k direct
samples. Their common marginal and diagonal pair probabilities suffice. -/
theorem upper_direct {q : Law Ω} {p : Y → ℝ} {a : Fin k → Ω → Y}
    (h : Shots q a p) (hk : 0 < k) (η : ℝ) (hp : 0 < η)
    (budget : (Fintype.card Y : ℝ) ≤ (k:ℝ)*η^2) :
    mean q (fun x => tvLoss p (frequency a x)) ≤ η/2 := by
  have ks : (0:ℝ) < k := by exact_mod_cast hk
  let c := (k:ℝ) * η
  have positive : 0 < c := mul_pos ks hp
  have step (x : Ω) (y : Y) :
      2*c*|p y - frequency a x y| ≤ 1 + c^2*(frequency a x y - p y)^2 := by
    rw [abs_sub_comm]
    have t := sq_nonneg (1-c*|frequency a x y-p y|)
    rw [sub_sq,mul_pow c,sq_abs] at t
    linarith
  have bound (x : Ω) : 4*c*tvLoss p (frequency a x) ≤
      Fintype.card Y + c^2 * ∑ y, (frequency a x y-p y)^2 := by
    have t := sum_le_sum (s:=univ) fun y _ => step x y
    simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at t
    unfold tvLoss
    linarith
  have agg := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (bound x) (q.pos x).le)
  simp only [mul_add,mul_left_comm (q.p _) (4*c),mul_left_comm (q.p _) (c^2),
    sum_add_distrib,← sum_mul,← mul_sum,q.norm,one_mul] at agg
  change 4*c*mean q (fun x => tvLoss p (frequency a x)) ≤
    Fintype.card Y + c^2 * mean q (fun x => ∑ y, (frequency a x y-p y)^2) at agg
  rw [h.multinomial hk] at agg
  have p2 : 0 ≤ ∑ y, p y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have e : c^2 * ((1-∑ y, p y^2) / k) ≤ (k:ℝ)*η^2 := by
    calc
      _ ≤ c^2 * (1/k) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ p2) ks.le) (sq_nonneg _)
      _ = _ := by unfold c; field_simp; ring
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*c)
  unfold c at *
  linarith

end SCVI.Risk
end


/-! The exact part of the law retained as sampling intervals tend to infinity. -/
noncomputable section
namespace SCVI.Mixing
open Ising Kinetic Kinetic.Protocol Kinetic.Layer SCV.Path Filter Topology Finset
open scoped Classical
variable {n : ℕ} [NeZero n] {A Y : Type} [Fintype Y]

def initial (μ : X n → ℝ) (k : Fin (n+1)) :=
  ∑ x, if countUp x = k then μ x else 0

def observation (K : A → X n → X n → ℝ) (word : List A) (μ : X n → ℝ)
    (f : Fin (n+1) → (Fin word.length → X n) → Y) (k : Fin (n+1)) (y : Y) :=
  ∑ x, (if countUp x = k then μ x else 0) * SCV.Path.readout (f k) (SCV.Path.mass K word x) y

/-- If the initial count is retained, the limiting TV distance of two data
laws is exactly the TV distance between their initial count distributions.
The later readout may depend arbitrarily on that count. -/
theorem retained (hn : 6 ≤ n) (r : Rates) (w : A → Fin n → ℝ) (hw : ∀ a i, 0 < w a i)
    (word : List A) (μ ν : X n → ℝ)
    (f : Fin (n+1) → (Fin word.length → X n) → Y) :
    Tendsto (fun t => (∑ k, ∑ y,
      |observation (fun a => sample r (w a) t) word μ f k y -
        observation (fun a => sample r (w a) t) word ν f k y|)/2)
      atTop (𝓝 ((∑ k, |initial μ k - initial ν k|)/2)) := by
  let K := fun (_ : A) (_ : X n) => equilibrium (n:=n) r
  let x0 : X n := fun _ => false
  let P := SCV.Path.mass K word x0
  have E (x : X n) : SCV.Path.mass K word x = P := by
    funext v
    unfold K P
    cases word <;> rfl
  have valid : Stochastic K := fun _ _ => equilibrium_law r
  have nonneg (k y) : 0 ≤ SCV.Path.readout (f k) P y := by
    refine sum_nonneg fun z _ => ?_
    split
    · exact mass_nn valid word x0 z
    · exact le_rfl
  have total (k) : ∑ y, SCV.Path.readout (f k) P y = 1 := by
    unfold SCV.Path.readout
    rw [sum_comm]
    simpa [P] using mass_sum valid word x0
  have lim (p : X n → ℝ) (k y) :
      Tendsto (fun t => observation (fun a => sample r (w a) t) word p f k y) atTop
        (𝓝 (initial p k * SCV.Path.readout (f k) P y)) := by
    unfold initial observation
    rw [sum_mul]
    refine tendsto_finset_sum univ fun x _ => ?_
    have h := readout_limit hn r w hw word x (f k) y
    change Tendsto _ _ (𝓝 (SCV.Path.readout (f k) (SCV.Path.mass K word x) y)) at h
    rw [E] at h
    exact h.const_mul _
  refine Tendsto.div_const (tendsto_finset_sum univ fun k _ => ?_) _
  have aux := tendsto_finset_sum univ fun y _ => ((lim μ k y).sub (lim ν k y)).abs
  simpa only [← sub_mul,abs_mul,abs_of_nonneg (nonneg k _),← mul_sum,total,mul_one] using aux

end SCVI.Mixing
end

/-! Scheduled history probabilities and derivatives in the randomized experiment. -/
noncomputable section
namespace SCVI.Design
open Ising Kinetic SCV.Design SCVI.Clock Finset
open scoped Classical
variable {n : ℕ} [NeZero n] {D W : Type} [Fintype W]

theorem races_consistent (r : Rates) (p : List (Setting n)) (v : Readings p)
    (x : X n) (c : Setting n → ℝ) (hc : ∀ a, dominates r n (c a))
    (L : Setting n → JointLaw n)
    (law : ∀ a, RenewalLaw (c a * totalRate a.w) (arrivals r a.w (c a)) (L a)) :
    history r p v x = SCV.Path.readout (record p x)
      (SCV.Path.mass (fun a z y => ∑' j, L a j a.t z y) p x) v := by
  rw [history_path]
  exact (congrFun (scheduled_history r Setting.w Setting.hw c hc L law Setting.t
    (fun a => a.ht.le) p x (record p)) v).symm

def jointRow (r : Rates) (p : W → List (Setting n)) (q : W → ℝ)
    (z : Σ w, Readings (p w)) (x : X n) := q z.1 * history r (p z.1) z.2 x

omit [Fintype W] in
theorem joint_prob (r : Rates) (p : W → List (Setting n)) (q : W → ℝ)
    (μ : X n → ℝ) (z : Σ w, Readings (p w)) :
    likelihood μ (jointRow r p q z) = q z.1 * likelihood μ (history r (p z.1) z.2) := by
  simp only [jointRow,likelihood,mul_sum,mul_left_comm (q z.1)]

theorem joint_law (r : Rates) (p : W → List (Setting n)) (q : W → ℝ)
    (μ : X n → ℝ) (pos : ∀ x, 0 < μ x) (total : ∑ x, μ x = 1)
    (nn : ∀ w, 0 ≤ q w) (norm : ∑ w, q w = 1) :
    (∀ z, 0 ≤ likelihood μ (jointRow r p q z)) ∧ ∑ z, likelihood μ (jointRow r p q z) = 1 := by
  constructor
  · intro z
    rw [joint_prob]
    exact mul_nonneg (nn _) (positive r _ _ pos _).le
  simp only [Fintype.sum_sigma,joint_prob,← mul_sum,likelihood_sum,total,mul_one,norm]

/-- Covariance of derivatives of the log of the joint probability. Protocols
of zero allocation contribute zero and require no score evaluation. -/
theorem joint_fisher (r : Rates) (p : W → List (Setting n))
    (μ : X n → ℝ) (pos : ∀ x, 0 < μ x) (B : D → X n → ℝ)
    (q : W → ℝ) (nn : ∀ w, 0 ≤ q w) (i j : D) :
    info (Y:=fun w => Readings (p w)) μ B q (fun w => history r (p w)) i j =
      ∑ z, likelihood μ (jointRow r p q z) *
        score μ (B i) (jointRow r p q z) * score μ (B j) (jointRow r p q z) := by
  rw [history_fisher r p μ pos B q i j,Fintype.sum_sigma]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have h := positive r (p w) μ pos v
  by_cases e : q w = 0
  · simp only [joint_prob,e,zero_mul]
  have z : 0 < likelihood μ (jointRow r p q ⟨w,v⟩) := by
    rw [joint_prob]
    exact mul_pos (lt_of_le_of_ne (nn w) (Ne.symm e)) h
  simp only [score_eq _ _ _ z,score_eq _ _ _ h,joint_prob]
  field_simp [h.ne']
  ring

end SCVI.Design
end

/-! Memoryless restart and the actual A/B/C menu in physical time. -/
noncomputable section
namespace SCVI.Clock
open Kinetic Kinetic.Uniform.Grid Ising Finset Filter Topology
open scoped Classical
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem restart_independent (w s : Fin n → ℝ) (t : ℝ) :
    (∏ i, tail (w i) (t+s i)) / (∏ i, tail (w i) t) = ∏ i, tail (w i) (s i) := by
  rw [← prod_div_distrib]
  exact prod_congr rfl fun i _ => restart _ _ _

theorem mark_limit (w : Fin n → ℝ) (h : ∀ i, 0 < w i) (i : Fin n) :
    Tendsto (fun t => mark w i * (1-tail (totalRate w) t)) atTop (𝓝 (mark w i)) := by
  simpa using ((tail_zero _ (total_pos h)).const_sub 1).const_mul (mark w i)

theorem menu_frequency (ν : ℝ) (p : 0 < ν) (a : Letter) (i : Fin 6) :
    0 < ν * freq a i := by
  apply mul_pos p
  cases a <;> simp only [freq,clock] <;> (try split) <;> norm_num

def duration (ν : ℝ) (w : List Letter) := (w.length : ℝ) * ((3/20)/ν)

theorem longest (ν : ℝ) (p : 0 < ν) (extra : Bool) :
    (∀ w ∈ menu extra, duration ν w ≤ (0.6:ℝ)/ν) ∧
    ∃ w ∈ menu extra, duration ν w = (0.6:ℝ)/ν := by
  constructor
  · intro w hw
    have H : (w.length : ℝ) ≤ 4 := by exact_mod_cast ((menu_iff extra w).mp hw).2.1
    calc
      _ ≤ 4 * ((3/20)/ν) := mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by ring
  refine ⟨[.A,.A,.A,.A],(menu_iff _ _).mpr ?_,?_⟩
  · cases extra <;> decide
  · norm_num [duration]
    ring

/-- All words over the specified menu and every finite-dimensional readout.
The ideal attempt rate is measured in inverse units of physical time. -/
theorem calibrated {Y : Type} (b k : ℝ) (nk : k ≠ 0) (ν : ℝ) (p : 0 < ν)
    (w : List Letter) (x : X 6) (f : X 6 → (Fin w.length → X 6) → Y) :
    let r := Kinetics.heat b k nk
    SCV.Path.readout (f x) (SCV.Path.mass
      (fun a z y => ∑' j, solution r (fun i => ν*freq a i) 1 j ((3/20)/ν) z y) w x) =
    SCV.Path.readout (f x) (SCV.Path.mass (fun a => sample r (freq a) (3/20)) w x) := by
  let r := Kinetics.heat b k nk
  let u := fun a i => ν*freq a i
  have E := scheduled_history r u (menu_frequency ν p) (fun _ => 1)
    (fun _ => heat_bound b k nk) (fun a => solution r (u a) 1)
    (fun a => solution_law r (u a) (menu_frequency ν p a) 1 one_pos)
    (fun _ => (3/20)/ν) (fun _ => by positivity) w x f
  have eq : (fun a => sample r (u a) ((3/20)/ν)) =
      (fun a => sample r (freq a) (3/20)) := by
    funext a
    exact physical_units r (freq a) ν _ p
  rw [eq] at E
  exact E

end SCVI.Clock
end
