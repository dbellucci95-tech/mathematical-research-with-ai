import VIGram

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
theorem gram32 : ∀ j : Idx, safeEntry 32 j = true := by decide +kernel
theorem gram33 : ∀ j : Idx, safeEntry 33 j = true := by decide +kernel
theorem gram34 : ∀ j : Idx, safeEntry 34 j = true := by decide +kernel
theorem gram35 : ∀ j : Idx, safeEntry 35 j = true := by decide +kernel
theorem gram36 : ∀ j : Idx, safeEntry 36 j = true := by decide +kernel
theorem gram37 : ∀ j : Idx, safeEntry 37 j = true := by decide +kernel
theorem gram38 : ∀ j : Idx, safeEntry 38 j = true := by decide +kernel
theorem gram39 : ∀ j : Idx, safeEntry 39 j = true := by decide +kernel
end Kinetic.Uniform.Grid.Fast.VI
