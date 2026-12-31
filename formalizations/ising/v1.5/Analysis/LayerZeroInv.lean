import LayerZeroInfo
import LayerZeroSpectral
noncomputable section
namespace Kinetic.Layer.Zero
open Ising
open scoped Classical
variable {n : ℕ} {T : Tags n} {x y : X n} {L : List (X n)} {A : M n → Prop}

def inv (L : List (X n)) (S : Submodule ℝ (F n)) (B : M n) :=
  Preserves realOps L B (fun v => v ∈ S)
theorem invOps (l : StateList L) (S : Submodule ℝ (F n)) : Ops (inv L S) L := by
  refine ⟨l,presClosed laws _ ⟨S.zero_mem,fun _ _ => S.add_mem,fun a _ => S.smul_mem a⟩,?_⟩
  intro f hf
  change act realOps L (diagonal realOps (fun _ => 1)) f ∈ S
  rw [actDiag realOps l]
  simpa only [realOps,one_mul]

end Kinetic.Layer.Zero
