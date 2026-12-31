import VIGram

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
theorem gram16 : ∀ j : Idx, safeEntry 16 j = true := by decide +kernel
theorem gram17 : ∀ j : Idx, safeEntry 17 j = true := by decide +kernel
theorem gram18 : ∀ j : Idx, safeEntry 18 j = true := by decide +kernel
theorem gram19 : ∀ j : Idx, safeEntry 19 j = true := by decide +kernel
theorem gram20 : ∀ j : Idx, safeEntry 20 j = true := by decide +kernel
theorem gram21 : ∀ j : Idx, safeEntry 21 j = true := by decide +kernel
theorem gram22 : ∀ j : Idx, safeEntry 22 j = true := by decide +kernel
theorem gram23 : ∀ j : Idx, safeEntry 23 j = true := by decide +kernel
end Kinetic.Uniform.Grid.Fast.VI
