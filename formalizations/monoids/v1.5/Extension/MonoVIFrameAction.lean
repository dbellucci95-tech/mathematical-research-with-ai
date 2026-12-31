import MonoVIFrameIdeals
noncomputable section
namespace Integral.Chart
open Mono Function Finsupp MulOpposite
universe u

variable {B K I : Type u} [Ring B] [Ring K] {a : B}
theorem action_iff (d : FreeImage a K I) (z : B) (x y : I →₀ K) :
    d.frame.act z x = y ↔ z * (d.iso x).val = (d.iso y).val := by
  change d.iso.symm (z • d.iso x) = y ↔ _
  rw [d.iso.symm_apply_eq,Subtype.ext_iff]
  rfl

variable {A L : Type u} {r : List A} (f : L → Delta r) (p q : List L)
local notation "xx" => full f p
local notation "yy" => full f q

/-- All ambient left word multiplications can be tested using these two monoid products. -/
theorem left_action (hf : OneToOne f) :
    ∃ d : FreeImage (basisWord xx yy r) (R p q) (LI f p q),
    ∀ z i t, ∃ j u, z * lc f p q (i,t) = lc f p q (j,u) ∧
      d.frame.act (pt z) (single i (pt t)) = single j (pt u) := by
  obtain ⟨d,h⟩ := left_chart f p q hf
  refine ⟨d,fun z i t => ?_⟩
  obtain ⟨v,e⟩ := lc_mem f p q i t
  obtain ⟨j,u,k⟩ := lc_hits f p q (z*v)
  have g : z * lc f p q (i,t) = lc f p q (j,u) := by rw [e,← mul_assoc,k]
  refine ⟨j,u,g,?_⟩
  rw [action_iff,h,h,← map_mul,g]

/-- In the right-hand comparison the ambient element is multiplied on the right. -/
theorem right_action (hf : OneToOne f) :
    ∃ d : FreeImage (op (basisWord xx yy r)) (R p q)ᵐᵒᵖ (RI f p q),
    ∀ z i t, ∃ j u, rc f p q (i,t) * z = rc f p q (j,u) ∧
      d.frame.act (op (pt z)) (single i (op (pt t))) = single j (op (pt u)) := by
  obtain ⟨d,h⟩ := right_chart f p q hf
  refine ⟨d,fun z i t => ?_⟩
  obtain ⟨v,e⟩ := rc_mem f p q i t
  obtain ⟨j,u,k⟩ := rc_hits f p q (v*z)
  have g : rc f p q (i,t) * z = rc f p q (j,u) := by rw [e,mul_assoc,k]
  refine ⟨j,u,g,?_⟩
  rw [action_iff,h,h,← op_mul,← map_mul,g]

end Integral.Chart
