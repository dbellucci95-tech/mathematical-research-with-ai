import VIGram

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
theorem gram8 : ∀ j : Idx, safeEntry 8 j = true := by decide +kernel
theorem gram9 : ∀ j : Idx, safeEntry 9 j = true := by decide +kernel
theorem gram10 : ∀ j : Idx, safeEntry 10 j = true := by decide +kernel
theorem gram11 : ∀ j : Idx, safeEntry 11 j = true := by decide +kernel
theorem gram12 : ∀ j : Idx, safeEntry 12 j = true := by decide +kernel
theorem gram13 : ∀ j : Idx, safeEntry 13 j = true := by decide +kernel
theorem gram14 : ∀ j : Idx, safeEntry 14 j = true := by decide +kernel
theorem gram15 : ∀ j : Idx, safeEntry 15 j = true := by decide +kernel
end Kinetic.Uniform.Grid.Fast.VI
