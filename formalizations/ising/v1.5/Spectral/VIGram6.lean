import VIGram

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
theorem gram48 : ∀ j : Idx, safeEntry 48 j = true := by decide +kernel
theorem gram49 : ∀ j : Idx, safeEntry 49 j = true := by decide +kernel
theorem gram50 : ∀ j : Idx, safeEntry 50 j = true := by decide +kernel
theorem gram51 : ∀ j : Idx, safeEntry 51 j = true := by decide +kernel
theorem gram52 : ∀ j : Idx, safeEntry 52 j = true := by decide +kernel
theorem gram53 : ∀ j : Idx, safeEntry 53 j = true := by decide +kernel
theorem gram54 : ∀ j : Idx, safeEntry 54 j = true := by decide +kernel
theorem gram55 : ∀ j : Idx, safeEntry 55 j = true := by decide +kernel
end Kinetic.Uniform.Grid.Fast.VI
