import VIGram

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
theorem gram24 : ∀ j : Idx, safeEntry 24 j = true := by decide +kernel
theorem gram25 : ∀ j : Idx, safeEntry 25 j = true := by decide +kernel
theorem gram26 : ∀ j : Idx, safeEntry 26 j = true := by decide +kernel
theorem gram27 : ∀ j : Idx, safeEntry 27 j = true := by decide +kernel
theorem gram28 : ∀ j : Idx, safeEntry 28 j = true := by decide +kernel
theorem gram29 : ∀ j : Idx, safeEntry 29 j = true := by decide +kernel
theorem gram30 : ∀ j : Idx, safeEntry 30 j = true := by decide +kernel
theorem gram31 : ∀ j : Idx, safeEntry 31 j = true := by decide +kernel
end Kinetic.Uniform.Grid.Fast.VI
