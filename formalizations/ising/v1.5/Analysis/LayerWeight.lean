import LayerAdjoint
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {A : M n → Prop} {L : List (X n)} {i j : Fin n}

theorem plusDiags {u v w : Pair → ℝ} (t : ∀ z, u z + v z = w z) :
    diagPair i j u + diagPair i j v = diagPair i j w := by
  funext x y
  simp only [diagPair,Pi.add_apply,diagonal,realOps,D,← t]
  split <;> ring

namespace Ops
variable (h : Ops A L)
include h

theorem inverseWeight (k : Frame i j) (r : Rates) (z : A (diagPair i j (weight r)))
    {w : Pair → ℝ} (p : A (directed i j true w)) :
    A (directed i j true (fun x => (weight r x)⁻¹ * w x)) := by
  let Z := Set.range (weight r)
  let a : Pair → Z := fun x => ⟨weight r x, x, rfl⟩
  let V : Submodule ℝ (Z → ℝ) := {
    carrier := {u | A (directed i j true (fun x => u (a x) * w x))}
    zero_mem' := by
      change A (directed i j true (fun x => (0:ℝ) * w x))
      refine Eq.mpr (congrArg A ?_) h.c.1
      funext x y
      simp [directed,dir,tf,shift,realOps]
    add_mem' := by
      intro a' b' ha hb
      change A (directed i j true (fun x => a' (a x) * w x)) at ha
      change A (directed i j true (fun x => b' (a x) * w x)) at hb
      refine Eq.mpr (congrArg A ?_) (h.add ha hb)
      funext x y
      simp only [directed,dir,tf,shift,Pi.add_apply]
      split <;> split <;> ring
    smul_mem' := by
      intro q v hv
      change A (directed i j true (fun x => v (a x)*w x)) at hv
      refine Eq.mpr (congrArg A ?_) (h.scale q hv)
      funext x y
      simp only [directed,dir,tf,shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      split <;> split <;> ring }
  let sig : Z → Unit → ℝ := fun x _ => x.val
  have inj : Function.Injective sig := fun _ _ e => Subtype.ext (congrFun e ())
  have stable : ∀ v ∈ V, ∀ b : Unit, (fun x => sig x b*v x) ∈ V := by
    intro v hv b
    change A (directed i j true (fun x => v (a x)*w x)) at hv
    change A (directed i j true (fun x => weight r x*v (a x)*w x))
    simp only [mul_assoc]
    exact h.waymul k true z hv
  have one : (fun _ => (1:ℝ)) ∈ V := by
    change A (directed i j true (fun x => 1*w x))
    simpa only [one_mul] using p
  letI : Fintype Z := Set.fintypeRange _
  exact interpolation Z Unit sig inj V stable _ one (fun _ => one_ne_zero)
    (fun x => x.val⁻¹)

theorem weighted (hn : 6 ≤ n) (k : Frame i j) (r : Rates) (s : StarClosed r A)
    (d : ∀ b, A (directed i j b (delta r b))) : A (diagPair i j (weight r)) ∧ A (D (spins i)) := by
  have star (b : Bool) := s _ (d b)
  simp_rw [twoDirAdj hn k] at star
  have a : A (directed i j false (dual r true (delta r true))) := star true
  have b : A (directed i j true (dual r false (delta r false))) := star false
  have z := h.add (h.waybracket k (d true) a) (h.waybracket k b (d false))
  rw [plusDiags (decompose r)] at z
  refine ⟨z,?_⟩
  have part := h.add (h.waybracket k (h.inverseWeight k r z (d true)) a)
    (h.waybracket k (h.inverseWeight k r z b) (d false))
  have g (x : Pair) : (weight r x)⁻¹ * delta r true x * dual r true (delta r true) x +
      (weight r x)⁻¹ * dual r false (delta r false) x * delta r false x = 1 := by
    rw [mul_assoc,mul_assoc,← mul_add,decompose,inv_mul_cancel₀ (weight_pos r x).ne']
  rw [plusDiags (w := fun _ => 1) g] at part
  simpa only [diagPair,mul_one,spins] using part
end Ops
end Kinetic.Layer
