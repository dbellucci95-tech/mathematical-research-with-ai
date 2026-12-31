import Even
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {A : M n → Prop} {L : List (X n)}
def bond (d : Fin n) (x : X n) := ∑ i, s (x i)*s (x (i+d))
def quadratic (a b : ℝ) (x : X n) := a * bond 1 x + b * bond (1+1) x
def ch (z : ℝ) := (Real.exp z + Real.exp (-z))/2
def sh (z : ℝ) := (Real.exp z - Real.exp (-z))/2

theorem expSpin (z : ℝ) (u v : Bool) :
    Real.exp (-(s u*s v)*z) = ch z - s u*s v * sh z := by
  cases u <;> cases v <;> norm_num [s,ch,sh] <;> ring
theorem spinNeg (x : Bool) : s (!x) = -s x := by cases x <;> norm_num [s]
theorem spinSq (x : Bool) : s x ^ 2 = 1 := by cases x <;> norm_num [s]
theorem spinExp (z : ℝ) (u : Bool) :
    Real.exp (-s u*z) + Real.exp (s u*z) = 2*ch z := by
  cases u <;> norm_num [s,ch] <;> ring
theorem escapeTerm (r : Rates) (hc : Constant r) :
    ∃ a : ℝ, 0 < a ∧ ∀ (x : X n) (i : Fin n),
    (localRate r x i + localRate r (negX x) i)/2 =
    a*ch r.b * (ch r.k^2 - ch r.k*sh r.k*(s (x (i-1))*s (x i)+s (x i)*s (x (i+1))) +
        sh r.k^2 * (s (x (i-1))*s (x (i+1)))) := by
  obtain ⟨a,ha,law⟩ := constant_law r hc
  refine ⟨a,ha,?_⟩
  have point (x : X n) (i : Fin n) :
      localRate r x i = a * Real.exp (-s (x i)*r.b) *
      (ch r.k - s (x i)*s (x (i-1))*sh r.k) * (ch r.k - s (x i)*s (x (i+1))*sh r.k) := by
    rw [← expSpin,← expSpin,mul_assoc a, mul_assoc a, ← Real.exp_add, ← Real.exp_add]
    obtain ⟨u,v⟩ := law (x (i-1),x (i+1))
    simp only [localRate,u,v]; simp only [t]
    cases x i <;> simp only [s,↓reduceIte,Bool.false_eq_true] <;> congr 2 <;> ring
  intro x i
  rw [point,point]
  simp only [negX,spinNeg,neg_neg,neg_mul_neg]
  have z := spinExp r.b (x i)
  rw [show Real.exp (s (x i)*r.b) = 2*ch r.b - Real.exp (-s (x i)*r.b) by linarith]
  ring_nf
  simp only [spinSq]
  <;> ring
theorem escape_even (r : Rates) (hc : Constant r) (h : Ops A L)
    (raw : A (rawAll n)) (d : A (D fun x => ∑ i, localRate r x i)) :
    ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a-b ≠ 0 ∧ A (D (quadratic a b)) := by
  obtain ⟨a,ha,e⟩ := escapeTerm (n:=n) r hc
  obtain ⟨u,v,w⟩ := coefficients a r.b r.k ha r.nk
  let c := a * ch r.b
  refine ⟨-2*c*ch r.k*sh r.k, c*sh r.k^2,v,u.ne',w,?_⟩
  have t := h.twist (h.complement raw) (fun x => by funext i; simp [negX]) d
  have eq (x : X n) :
      ((∑ i,localRate r x i) + (∑ i,localRate r (negX x) i))/2 =
      n*c*ch r.k^2 + quadratic (-2*c*ch r.k*sh r.k) (c*sh r.k^2) x := by
    have e1 : (∑ i, s (x (i-1))*s (x i)) = bond 1 x := by
      simpa [bond] using (Equiv.sum_comp (Equiv.subRight (1 : Fin n)) (fun i => s (x i)*s (x (i+1))))
    have e2 : (∑ i, s (x (i-1))*s (x (i+1))) = bond (1+1) x := by
      simpa [bond,← add_assoc] using (Equiv.sum_comp (Equiv.subRight (1 : Fin n)) (fun i => s (x i)*s (x (i+(1+1)))))
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    simp only [e,← Finset.mul_sum,Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,e1,e2]
    simp only [c,quadratic,bond]
    ring
  refine Eq.mpr (congrArg A ?_) (h.sub (h.scale (1/2) (h.add d t)) (h.scale (n*c*ch r.k^2) h.one))
  funext x y
  by_cases z : x=y
  · subst y; simp only [D,diagonal,realOps,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,↓reduceIte]; linarith [eq x]
  · simp [D,diagonal,z,realOps]
end Kinetic.Layer
