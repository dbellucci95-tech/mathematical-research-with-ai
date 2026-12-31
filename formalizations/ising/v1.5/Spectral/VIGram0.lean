import VIGram

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
theorem gram0 : ∀ j : Idx, safeEntry 0 j = true := by decide +kernel
theorem gram1 : ∀ j : Idx, safeEntry 1 j = true := by decide +kernel
theorem gram2 : ∀ j : Idx, safeEntry 2 j = true := by decide +kernel
theorem gram3 : ∀ j : Idx, safeEntry 3 j = true := by decide +kernel
theorem gram4 : ∀ j : Idx, safeEntry 4 j = true := by decide +kernel
theorem gram5 : ∀ j : Idx, safeEntry 5 j = true := by decide +kernel
theorem gram6 : ∀ j : Idx, safeEntry 6 j = true := by decide +kernel
theorem gram7 : ∀ j : Idx, safeEntry 7 j = true := by decide +kernel
end Kinetic.Uniform.Grid.Fast.VI
