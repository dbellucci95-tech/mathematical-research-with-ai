import LayerTVLocal
import LayerTVMatch
noncomputable section
namespace Kinetic.Layer.TV
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n]

theorem move (b k : ℝ) (nk : k ≠ 0) (τ : ℝ) (ht : 0 ≤ τ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (sym : ∀ i j, (i=0 ↔ j=0) → w i = w j)
    (f : F n) (a d : ℝ) (g : Good f a d) :
    Good ((τ • Matrix.of (Q (Kinetics.heat b k nk) w) +
      Matrix.diagonal (fun _ => ∑ i, τ*w i) : MatR n).mulVec f)
      ((∑ i,τ*w i)*a) ((∑ i,τ*w i)*(d+2*|k| *a)) := by
  let r := Kinetics.heat b k nk
  have box (x : X n) (i : Fin n) : 0 ≤ avg r f x i ∧ avg r f x i ≤ a := by
    have p := (local_pos r x i).le
    have q : localRate r x i ≤ 1 := rateBound _ _ _ _ _
    unfold avg
    constructor
    · exact add_nonneg (mul_nonneg p (g.1 _).1) (mul_nonneg (sub_nonneg.mpr q) (g.1 _).1)
    have t := add_le_add (mul_le_mul_of_nonneg_left (g.1 (toggle i x)).2 p)
      (mul_le_mul_of_nonneg_left (g.1 x).2 (sub_nonneg.mpr q))
    linarith
  constructor
  · intro x
    rw [shifted,Finset.sum_mul]
    exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg ht (hw i)) (box x i).1,
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (box x i).2 (mul_nonneg ht (hw i))⟩
  intro x y e
  rw [shifted,shifted,sub_le_iff_le_add,Finset.sum_mul,← Finset.sum_add_distrib]
  apply matching e
  intro i j h z
  rw [sym i j z,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ht (hw j))
  have fl : f (toggle i x) - f (toggle j y) ≤ d := by
    apply g.2
    refine ⟨by rw [changeSum,changeSum,e.1,h],?_⟩
    intro l hl
    have lz : l = 0 := Fin.ext hl
    have v := e.2 l hl
    by_cases p : i=0
    · simp [toggle,lz,p,z.mp p,show x 0 = y 0 from e.2 0 rfl]
    have w := mt z.mpr p
    simp [toggle,lz,Ne.symm p,Ne.symm w,show x 0 = y 0 from e.2 0 rfl]
  have p := (local_pos r x i).le
  have q : localRate r x i ≤ 1 := rateBound _ _ _ _ _
  have t := add_le_add (mul_le_mul_of_nonneg_left fl p)
    (mul_le_mul_of_nonneg_left (g.2 x y e) (sub_nonneg.mpr q))
  have dd : |f (toggle j y)-f y| ≤ a := abs_sub_le_iff.mpr
    ⟨by linarith [(g.1 (toggle j y)).2,(g.1 y).1], by linarith [(g.1 (toggle j y)).1,(g.1 y).2]⟩
  have de : |localRate r x i-localRate r y j| ≤ 2*|k| := localLip _ _ _ h
  have de' := mul_le_mul de dd (abs_nonneg _) (by positivity)
  rw [← abs_mul] at de'
  have u := (le_abs_self _).trans de'
  change avg r f x i ≤ d+2*|k| *a + avg r f y j
  unfold avg
  linarith only [u,t]

theorem step (b k : ℝ) (nk : k ≠ 0) (τ : ℝ) (ht : 0 ≤ τ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (sym : ∀ i j, (i=0 ↔ j=0) → w i = w j)
    (f : F n) (d : ℝ) (g : Good f 1 d) :
    Good ((Matrix.of (sample (Kinetics.heat b k nk) w τ)).mulVec f) 1
      (d+(∑ i,τ*w i)*(2*|k|)) :=
  flow _ _ _ (move b k nk τ ht w hw sym) g (sample_stochastic _ _ hw τ ht)
end Kinetic.Layer.TV
noncomputable section
namespace Kinetic.Layer.TV
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n]

/-- Every interval records its nonnegative duration and whether the clock is tagged. -/
abbrev Plan := List (ℝ × Bool)
def length (p : Plan) := (p.map Prod.fst).sum
def freq (n : ℕ) [NeZero n] (ε : ℝ) (u : Bool) : Fin n → ℝ :=
  if u then clock 0 ε else fun _ => 1

/-- Event probability of all sensor readings, beginning at the current state. -/
def law (r : Rates) (ε : ℝ) : Plan → (List ℤ → Prop) → F n
| [], E, x => if E [sensor x] then 1 else 0
| (τ,u)::p, E, x =>
  (Matrix.of (sample r (freq n ε u) τ)).mulVec
    (law r ε p (fun v => E (sensor x :: v))) x

theorem bound (b k : ℝ) (nk : k ≠ 0) (ε : ℝ) (he : -1 < ε)
    (p : Plan) (ok : ∀ a ∈ p, 0 ≤ a.1) (E : List ℤ → Prop) :
    Good (n:=n) (law (Kinetics.heat b k nk) ε p E) 1
      (2*((n:ℝ)+max 0 ε)*length p*|k|) := by
  induction p generalizing E with
  | nil =>
    constructor
    · intro x; simp [law];split <;> norm_num
    intro x y g; simp [law,g.1,length]
  | cons a p ih =>
    obtain ⟨τ,u⟩ := a
    have ht : 0 ≤ τ := ok _ (List.mem_cons_self ..)
    have h := ih (fun a h => ok a (List.mem_cons_of_mem _ h))
    let w := freq n ε u
    have hw : ∀ i, 0 ≤ w i := by
      intro i; cases u <;> simp only [w,freq,clock,Bool.false_eq_true,↓reduceIte] <;> (try split_ifs) <;> linarith
    have sym : ∀ i j, (i=0 ↔ j=0) → w i = w j := by
      intro i j e; cases u <;> simp [w,freq,clock,e]
    have z (m : ℤ) := step b k nk τ ht w hw sym _ _ (h (fun v => E (m :: v)))
    constructor
    · intro x; exact (z (sensor x)).1 x
    intro x y g
    simp only [law, g.1]
    refine le_trans ((z (sensor y)).2 x y g) ?_
    have sw : ∑ i,w i ≤ (n:ℝ)+max 0 ε := by
      have v (i : Fin n) : w i ≤ 1 + if i=0 then max 0 ε else 0 := by
        cases u <;> simp only [w,freq,clock,Bool.false_eq_true,↓reduceIte] <;>
          split_ifs <;> linarith [le_max_left (0:ℝ) ε, le_max_right (0:ℝ) ε]
      simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => v i)
    rw [← Finset.mul_sum]
    simp only [length,List.map,List.sum_cons]
    have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sw ht)
      (by positivity : 0 ≤ 2*|k|)
    linarith only [t]

theorem total_variation (b k : ℝ) (nk : k ≠ 0) (ε : ℝ) (he : -1 < ε)
    (p : Plan) (ok : ∀ a ∈ p, 0 ≤ a.1) (x y : X n) (m : sensor x = sensor y)
    (z : x 0 = y 0) (E : List ℤ → Prop) :
    |law (Kinetics.heat b k nk) ε p E x - law (Kinetics.heat b k nk) ε p E y| ≤
      min 1 (2*((n:ℝ)+max 0 ε)*length p*|k|) := by
  have g := bound (n:=n) b k nk ε he p ok E
  have e : ∀ i : Fin n, i.val = 0 → x i = y i := by
    intro i hi; rw [show i=0 from Fin.ext hi]; exact z
  apply le_min
  · exact abs_sub_le_iff.mpr ⟨by linarith [(g.1 x).2,(g.1 y).1], by linarith [(g.1 y).2,(g.1 x).1]⟩
  exact abs_sub_le_iff.mpr ⟨g.2 x y ⟨m,e⟩,g.2 y x ⟨m.symm,fun i h => (e i h).symm⟩⟩
end Kinetic.Layer.TV
#print axioms Kinetic.Layer.TV.total_variation
