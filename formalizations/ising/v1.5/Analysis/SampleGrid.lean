import SpectralTail
import SampleBounds
noncomputable section
namespace Kinetic.Uniform.Grid
open Ising
open scoped Classical

/-- Componentwise lower enclosure on the grid with spacing 1/d. -/
def down (d x : ℝ) : ℝ := (⌊d*x⌋₊ : ℝ)/d

variable {d : ℝ}

theorem down_nonneg (hd : 0 < d) (x : ℝ) : 0 ≤ down d x :=
  div_nonneg (Nat.cast_nonneg _) hd.le

theorem down_le (hd : 0 < d) {x : ℝ} (p : 0 ≤ x) : down d x ≤ x := by
  rw [down, div_le_iff₀ hd,mul_comm x]
  exact Nat.floor_le (mul_nonneg hd.le p)

theorem down_mono (hd : 0 < d) : Monotone (down d) := by
  intro x y le
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.floor_mono (mul_le_mul_of_nonneg_left le hd.le))) hd.le

theorem down_error (hd : 0 < d) (x : ℝ) : x - down d x < 1 / d := by
  rw [sub_lt_iff_lt_add,down,←add_div,lt_div_iff₀ hd,mul_comm,add_comm]
  exact Nat.lt_floor_add_one _

theorem down_exact (hd : 0 < d) (n : ℕ) : down d (n/d) = n/d := by
  rw [down,mul_div_cancel₀ _ hd.ne',Nat.floor_natCast]

theorem down_mul (D n : ℕ) (h : 0 < (D:ℝ)) :
    down D ((n:ℝ)/(D*D:ℝ)) = ((n/D : ℕ):ℝ)/D := by
  rw [down,← div_div, ← mul_div_assoc, mul_div_cancel₀ _ h.ne',
    Nat.floor_div_natCast,Nat.floor_natCast]

variable {α : Type} [Fintype α]
abbrev Mat (α : Type) := Matrix α α ℝ

/-- A lower substochastic approximation, quantified by its lost row mass. -/
structure Lower (A B : Mat α) (e : ℝ) : Prop where
  pos : ∀ x y, 0 ≤ B x y
  le : ∀ x y, B x y ≤ A x y
  mass : ∀ x, 1-e ≤ ∑ y, B x y

theorem Lower.upper {A B : Mat α} {e : ℝ} (h : Lower A B e) (p : Markov A) (x : α) :
    ∑ y, B x y ≤ 1 :=
  (Finset.sum_le_sum (s:=Finset.univ) (fun y _ => h.le x y)).trans (p.2 x).le

theorem Lower.error {A B : Mat α} {e : ℝ} (h : Lower A B e) (p : Markov A) (x : α) :
    (∑ y, |A x y - B x y|) ≤ e := by
  simp only [abs_of_nonneg (sub_nonneg.mpr (h.le x _)), Finset.sum_sub_distrib, p.2]
  linarith [h.mass x]

theorem lower_self {A : Mat α} (p : Markov A) : Lower A A 0 :=
  ⟨p.1,fun _ _ => le_rfl,fun x => by rw [sub_zero,p.2]⟩

def floorM (d : ℝ) (A : Mat α) : Mat α := Matrix.of fun x y => down d (A x y)

theorem Lower.round {A B : Mat α} {e : ℝ} (h : Lower A B e) (hd : 0 < d) :
    Lower A (floorM d B) (e+(Fintype.card α:ℝ)/d) := by
  refine ⟨fun _ _ => down_nonneg hd _,fun x y => (down_le hd (h.pos x y)).trans (h.le x y),?_⟩
  intro x
  have E := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => (down_error hd (B x y)).le)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← mul_div_assoc,mul_one] at E
  simp only [floorM,Matrix.of_apply]
  linarith [h.mass x]

theorem Lower.mul {A B C E : Mat α} {e f : ℝ} (h : Lower A B e) (k : Lower C E f)
    (pa : Markov A) (pf : 0 ≤ f) : Lower (A*C) (B*E) (e+f) := by
  constructor
  · intro x y
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (h.pos x z) (k.pos z y)
  · intro x y
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact Finset.sum_le_sum fun z _ => mul_le_mul (h.le x z) (k.le z y) (k.pos z y) (pa.1 x z)
  intro x
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have E₁ := Finset.sum_le_sum (s:=Finset.univ)
    (fun z _ => mul_le_mul_of_nonneg_left (k.mass z) (h.pos x z))
  rw [←Finset.sum_mul] at E₁
  apply le_trans _ E₁
  linarith [h.mass x,mul_le_of_le_one_left pf (h.upper pa x)]

variable [DecidableEq α]

def power (d : ℝ) (P : Mat α) : ℕ → Mat α
  | 0 => 1
  | j+1 => floorM d (power d P j * floorM d P)

theorem power_lower (hd : 0 < d) {P : Mat α} (p : Markov P) (j : ℕ) :
    Lower (P^j) (power d P j) (2*(Fintype.card α:ℝ)*j/d) := by
  induction j with
  | zero =>
    have u := lower_self (markov_pow p 0)
    simpa [power] using u
  | succ j ih =>
    rw [pow_succ,power]
    have w := (ih.mul ((lower_self p).round hd) (markov_pow p j) (by positivity)).round hd
    convert w using 1
    push_cast
    ring

end Kinetic.Uniform.Grid
