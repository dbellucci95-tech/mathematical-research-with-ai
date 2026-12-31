import LayerZeroLower
import LayerZeroUpper
namespace Kinetic.Layer.Zero
theorem classification : Classification := by
  intro n T L l b ε τ _ ne ht
  have eq := le_antisymm (upper T l b ε τ ht) (lower T l b ε τ ne ht)
  exact ⟨eq,eq.symm ▸ dimension T⟩
open Ising
theorem oneTag {n : ℕ} (i : Fin n) (L : List (X n)) (l : StateList L)
    (b ε τ : ℝ) (he : -1 < ε) (ne : ε ≠ 0) (ht : 0 < τ) :
    Module.finrank ℝ (span {i} L b ε τ) = 2*n := by
  rw [(classification n {i} L l b ε τ he ne ht).2,Finset.card_singleton,pow_one]
  have := i.isLt
  omega
end Kinetic.Layer.Zero
