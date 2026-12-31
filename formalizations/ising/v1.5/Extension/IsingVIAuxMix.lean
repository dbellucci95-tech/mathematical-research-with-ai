import Attempts
import IsingPositive
import SpectralNormalized

/-! Loss of information at long sampling intervals and vanishing contrast. -/
noncomputable section
namespace SCVI.Mixing
open Ising Kinetic Kinetic.Protocol Kinetic.Layer.TV SCV.Path Filter Topology
open scoped Classical
variable {n : ℕ} [NeZero n]

theorem split_time (r : Rates) (w : Fin n → ℝ) (s t : ℝ) (x y : X n) :
    sample r w (s+t) x y = ∑ z, sample r w s x z * sample r w t z y := by
  let G := Matrix.of (Q r w)
  have co : Commute (s • G) (t • G) := ((Commute.refl G).smul_left s).smul_right t
  unfold sample
  rw [add_smul,Matrix.exp_add_of_commute ℝ _ _ co,Matrix.mul_apply]

theorem entry_le {I : Type} [Fintype I] (v : I → ℝ) (nn : ∀ i, 0 ≤ v i)
    (h : ∑ i, v i = 1) (i : I) : v i ≤ 1 :=
  (Finset.single_le_sum (f:=v) (fun j _ => nn j) (Finset.mem_univ i)).trans h.le

/-- Uniform geometric decay. One strictly positive stochastic time unit
dominates a fixed positive multiple of the Gibbs law. -/
theorem geometric (hn : 6 ≤ n) (r : Rates) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (k : ℕ) (t : ℝ), k ≤ t →
      ∀ x y, |sample r w t x y - equilibrium r y| ≤ q ^ k := by
  let P := sample r w
  let π := equilibrium (n:=n) r
  have law : Distribution π := equilibrium_law r
  have upper (x) : π x ≤ 1 := entry_le π law.1 law.2 x
  have hw' (i) := (hw i).le
  have st t ht : Kinetic.Stochastic (P t) := sample_stochastic r w hw' t ht
  obtain ⟨p,_,lo⟩ := Finset.exists_min_image (Finset.univ : Finset (X n × X n))
    (fun z => P 1 z.1 z.2) Finset.univ_nonempty
  let c := P 1 p.1 p.2
  have cpos : 0 < c := sample_positive r w hw 1 one_pos p.1 p.2
  have cle : c ≤ 1 := entry_le _ ((st 1 zero_le_one).1 p.1) ((st 1 zero_le_one).2 p.1) p.2
  have minor (x z : X n) : c * π z ≤ P 1 x z :=
    (mul_le_of_le_one_right cpos.le (upper z)).trans (lo (x,z) (Finset.mem_univ _))
  refine ⟨1-c,sub_nonneg.mpr cle,sub_lt_self _ cpos,?_⟩
  intro k
  induction k with
  | zero =>
    intro t ht x y
    have mark := st t (by simpa using ht)
    rw [pow_zero]
    change |P t x y - π y| ≤ 1
    apply abs_sub_le_iff.mpr
    exact ⟨(sub_le_self _ (law.1 y)).trans (entry_le _ (mark.1 x) (mark.2 x) y),
      (sub_le_self _ (mark.1 x y)).trans (upper y)⟩
  | succ k ih =>
    intro t ht x y
    have h : (k : ℝ) ≤ t-1 := by push_cast at ht; linarith
    have g : 0 ≤ t-1 := (Nat.cast_nonneg k).trans h
    let a (z : X n) := P 1 x z - c * π z
    have ha (z) : 0 ≤ a z := sub_nonneg.mpr (minor x z)
    have total : ∑ z, a z = 1-c := by
      simp only [a,Finset.sum_sub_distrib,← Finset.mul_sum,law.2,mul_one,(st 1 zero_le_one).2]
    have stat : ∑ z, π z * P (t-1) z y = π y :=
      equilibrium_stationary hn r w hw' _ g y
    have step : ∑ z, P 1 x z * P (t-1) z y = P t x y := by
      unfold P
      rw [← split_time,show 1 + (t - 1) = t by ring]
    have eq : P t x y - π y = ∑ z, a z * (P (t-1) z y - π y) := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total]
      simp only [a,sub_mul,Finset.sum_sub_distrib,step,mul_assoc,← Finset.mul_sum,stat]
      ring
    change |P t x y - π y| ≤ _
    rw [eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have b (z) : |a z * (P (t-1) z y - π y)| ≤ a z * (1-c)^k := by
      rw [abs_mul,abs_of_nonneg (ha z)]
      exact mul_le_mul_of_nonneg_left (ih _ h z y) (ha z)
    refine (Finset.sum_le_sum (fun z _ => b z)).trans ?_
    rw [← Finset.sum_mul,total,pow_succ']

theorem equilibrates (hn : 6 ≤ n) (r : Rates) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (x y : X n) :
    Tendsto (fun t => sample r w t x y) atTop (𝓝 (equilibrium r y)) := by
  obtain ⟨q,_,lt,b⟩ := geometric hn r w hw
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one e lt
  filter_upwards [eventually_ge_atTop (k:ℝ)] with t ht
  rw [Real.dist_eq]
  exact (b k t ht x y).trans_lt hk

variable {A Y : Type} [Fintype Y]

/-- Every sampled state tends to a fresh equilibrium draw. The readout applies
only to times 1 through m. An initial count can be appended as a fixed input. -/
theorem path_limit (hn : 6 ≤ n) (r : Rates) (w : A → Fin n → ℝ) (hw : ∀ a i, 0 < w a i)
    (word : List A) (x : X n) (v : Fin word.length → X n) :
    Tendsto (fun t => SCV.Path.mass (fun a => sample r (w a) t) word x v)
      atTop (𝓝 (SCV.Path.mass (fun _ _ => equilibrium r) word x v)) := by
  induction word generalizing x with
  | nil => simp only [SCV.Path.mass]; exact tendsto_const_nhds
  | cons a word ih =>
    simp only [SCV.Path.mass]
    exact (equilibrates hn r (w a) (hw a) x _).mul (ih _ _)

omit [Fintype Y] in
theorem readout_limit (hn : 6 ≤ n) (r : Rates) (w : A → Fin n → ℝ) (hw : ∀ a i, 0 < w a i)
    (word : List A) (x : X n) (f : (Fin word.length → X n) → Y) (y : Y) :
    Tendsto (fun t => readout f (SCV.Path.mass (fun a => sample r (w a) t) word x) y)
      atTop (𝓝 (readout f (SCV.Path.mass (fun _ _ => equilibrium r) word x) y)) := by
  unfold SCV.Path.readout
  refine tendsto_finset_sum _ (fun v _ => ?_)
  by_cases a : f v = y
  · simp only [if_pos a]; exact path_limit hn r w hw word x v
  · simp only [if_neg a]; exact tendsto_const_nhds

theorem contrast_limit (r : Rates) (τ : ℝ) (ht : 0 ≤ τ) (w : List Bool) (x : X n)
    (f : (Fin w.length → X n) → Y) :
    Tendsto (fun ε => ∑ y,
      |readout f (SCV.Path.mass (fun a => sample r (freq n ε a) τ) w x) y -
       readout f (SCV.Path.mass (fun _ => sample r (fun _ => 1) τ) w x) y|)
      (𝓝 0) (𝓝 0) := by
  have top : Tendsto (fun ε : ℝ => w.length * (τ * (|ε| * boundTag r n))) (𝓝 0) (𝓝 0) := by
    simpa using (((tendsto_id : Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0)).abs.mul_const (boundTag r n)).const_mul τ).const_mul
      (w.length : ℝ)
  refine tendsto_const_nhds.squeeze' top (Eventually.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
  filter_upwards [eventually_gt_nhds (show (-1:ℝ)<0 by norm_num)] with ε he
  exact contrast_bound r ε τ he ht w x f
/-- For any observation of the initial sensor and subsequent states,
equal initial sensors give asymptotically identical data. -/
theorem equal_sensor (hn : 6 ≤ n) (r : Rates) (w : A → Fin n → ℝ) (hw : ∀ a i, 0 < w a i)
    (word : List A) (x x' : X n) (h : sensor x = sensor x')
    (f : Int → (Fin word.length → X n) → Y) :
    Tendsto (fun t => ∑ y,
      |SCV.Path.readout (f (sensor x)) (SCV.Path.mass (fun a => sample r (w a) t) word x) y -
       SCV.Path.readout (f (sensor x')) (SCV.Path.mass (fun a => sample r (w a) t) word x') y|)
      atTop (𝓝 0) := by
  have E : SCV.Path.mass (fun (_ : A) _ => equilibrium r) word x =
      SCV.Path.mass (fun (_ : A) _ => equilibrium r) word x' := by
    funext v
    cases word <;> simp only [SCV.Path.mass]
  rw [h]
  have claim (y : Y) := ((readout_limit hn r w hw word x (f (sensor x')) y).sub
    (readout_limit hn r w hw word x' (f (sensor x')) y)).abs
  simpa only [E, sub_self, abs_zero, Finset.sum_const_zero] using
    (tendsto_finset_sum Finset.univ fun y _ => claim y)
end SCVI.Mixing
