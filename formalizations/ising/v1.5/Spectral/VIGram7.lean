import VIGram

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
theorem gram56 : ∀ j : Idx, safeEntry 56 j = true := by decide +kernel
theorem gram57 : ∀ j : Idx, safeEntry 57 j = true := by decide +kernel
theorem gram58 : ∀ j : Idx, safeEntry 58 j = true := by decide +kernel
theorem gram59 : ∀ j : Idx, safeEntry 59 j = true := by decide +kernel
theorem gram60 : ∀ j : Idx, safeEntry 60 j = true := by decide +kernel
theorem gram61 : ∀ j : Idx, safeEntry 61 j = true := by decide +kernel
theorem gram62 : ∀ j : Idx, safeEntry 62 j = true := by decide +kernel
theorem gram63 : ∀ j : Idx, safeEntry 63 j = true := by decide +kernel
end Kinetic.Uniform.Grid.Fast.VI
