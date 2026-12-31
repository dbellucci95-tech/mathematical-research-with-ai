import LayerZero
noncomputable section
namespace Kinetic.Layer.Zero
open Ising
open scoped Classical
variable {n : ℕ} {T : Tags n} {x y : X n} {L : List (X n)}

def logMass (b : ℝ) (x : X n) := (sensor x : ℝ)*b

def W0 (b : ℝ) : (Matrix (X n) (X n) ℝ)ˣ where
  val := Matrix.diagonal fun x => Real.exp (logMass b x /2)
  inv := Matrix.diagonal fun x => Real.exp (-(logMass b x /2))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simpa [← Real.exp_add] using (Matrix.diagonal_one (n:=X n) (α:=ℝ))
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simpa [← Real.exp_add] using (Matrix.diagonal_one (n:=X n) (α:=ℝ))

theorem cpos (b : ℝ) (a : Bool) : 0 < c b a := inv_pos.mpr (add_pos one_pos (Real.exp_pos _))
theorem db (b : ℝ) (a : Bool) : c b (!a) = Real.exp (2*s a*b) * c b a := by
  have q : 0 < 1 + Real.exp (2*s a*b) := add_pos one_pos (Real.exp_pos _)
  have p := Real.exp_pos (2*s a*b)
  have d : 0 < 1 + (Real.exp (2*s a*b))⁻¹ := add_pos one_pos (inv_pos.mpr p)
  unfold c
  rw [show 2*s (!a)*b = -(2*s a*b) by cases a <;> simp [s],Real.exp_neg]
  field_simp
  ring

theorem site_db (b : ℝ) (i : Fin n) (x y : X n) :
    Real.exp (logMass b y) * site b i y x = Real.exp (logMass b x) * site b i x y := by
  by_cases e : x=y
  · rw [e]
  by_cases a : y = toggle i x
  · subst y
    simp only [site,tf,shift,D,diagonal,realOps,Pi.sub_apply,e,Ne.symm e,toggleTwice,↓reduceIte,
      sub_zero,toggleAt,db b (x i)]
    rw [← mul_assoc,← Real.exp_add]
    congr 2
    unfold logMass
    rw [changeSum]; push_cast; rw [spin]; ring
  have ne : x ≠ toggle i y := fun v => a (by rw [v,toggleTwice])
  simp [site,tf,shift,D,diagonal,realOps,e,Ne.symm e,a,ne]

theorem herm (b : ℝ) (w : Fin n → ℝ) :
    (rotate (W0 b) (Matrix.of (gen b w))).IsHermitian := by
  have g (i j : X n) :
      rotate (W0 b) (Matrix.of (gen b w)) i j =
      Real.exp (logMass b i /2 - logMass b j /2) * gen b w i j := by
    change (Matrix.diagonal (fun x : X n => Real.exp (logMass b x /2)) * Matrix.of (gen b w) *
      Matrix.diagonal (fun x => Real.exp (-(logMass b x /2))) : Matrix (X n) (X n) ℝ) i j = _
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_right_comm,← Real.exp_add,sub_eq_add_neg]
    rfl
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply,star_trivial,g,g]
  have z : Real.exp (logMass b j) * gen b w j i = Real.exp (logMass b i) * gen b w i j := by
    simp only [gen,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_left_comm,site_db,mul_left_comm]
  apply mul_left_cancel₀ (Real.exp_pos ((logMass b i + logMass b j)/2)).ne'
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add,
    show (logMass b i + logMass b j)/2 + (logMass b j/2 - logMass b i/2) = logMass b j by ring,
    show (logMass b i + logMass b j)/2 + (logMass b i/2 - logMass b j/2) = logMass b i by ring]
  exact z

theorem recover (b τ : ℝ) (ht : 0 < τ) (w : Fin n → ℝ)
    {A : M n → Prop} (h : Ops A L) : A (step b τ w) ↔ A (gen b w) :=
  similar_recovery (asAlgebra L h.l A h.c h.one) (Matrix.of (gen b w)) (W0 b) (herm b w) τ ht
end Kinetic.Layer.Zero
