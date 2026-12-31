import LayerStep
import SpectralGibbs
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {A : M n → Prop} {L : List (X n)} {i j : Fin n}

def delta (r : Rates) (b : Bool) (x : Pair) :=
  rate r b false x - rate r b true x

def dual (r : Rates) (b : Bool) (w : Pair → ℝ) (x : Pair) :=
  Real.exp (2*s b * (r.b+r.k*t x)) * w x

def StarClosed (r : Rates) (A : M n → Prop) := ∀ M, A M → A (adjoint r M)

theorem oneDirAdj (hn : 6 ≤ n) (k : Frame i j) (r : Rates) (b : Bool) (w : Pair → ℝ) :
    adjoint r (tf i (dir i j b w)) = tf i (dir i j (!b) (dual r b w)) := by
  funext x y
  by_cases e : y = toggle i x
  · subst y
    have d := energy_flip hn r x (toggle i x) i ((changes_iff i _ _).mpr rfl)
    rw [k.next,toggleAt] at d
    simp only [adjoint,tf,shift,toggleTwice,↓reduceIte,dir,toggleAt]
    rw [show toggle i x (i-1) = x (i-1) by simp [toggle,k.before],
        show toggle i x j = x j by simp [toggle,Ne.symm k.diff]]
    unfold gibbs
    rw [mul_div_right_comm, ← Real.exp_sub]
    cases b <;> cases a : x i <;> simp [dual,s,gate,a] at d ⊢
      <;> left <;> linarith
  have ey : x ≠ toggle i y := fun v => e (by rw [v,toggleTwice])
  simp [adjoint,tf,shift,e,ey]

theorem twoDirAdj (hn : 6 ≤ n) (k : Frame i j) (r : Rates) (b : Bool) (w : Pair → ℝ) :
    adjoint r (directed i j b w) = directed i j (!b) (dual r b w) := by
  have eq (a : Bool) (u : Pair → ℝ) (x y : X n) :
      tf (rev i) (fun z => dir i j a u (reflect z)) x y =
      tf i (dir i j a u) (reflect x) (reflect y) := by
    have iff : reflect y = toggle i (reflect x) ↔ y = toggle (rev i) x := by
      constructor
      · intro t
        simpa [refTog] using congrArg reflect t
      · rintro rfl; simp [refTog]
    simp [tf,shift,iff]
  funext x y
  simp only [adjoint,directed,Pi.add_apply,eq,mul_add,add_div]
  congr 1
  · exact congrFun (congrFun (oneDirAdj hn k r b w) x) y
  simpa only [adjoint,gibbs_reflect] using
    congrFun (congrFun (oneDirAdj hn k r b w) (reflect x)) (reflect y)

theorem decompose (r : Rates) (z : Pair) :
    delta r true z * dual r true (delta r true) z +
    dual r false (delta r false) z * delta r false z = weight r z := by
  simp [weight,dual,delta,rate,s]; ring
end Kinetic.Layer
