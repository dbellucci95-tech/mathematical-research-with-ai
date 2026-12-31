import VIGram

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
theorem gram40 : ∀ j : Idx, safeEntry 40 j = true := by decide +kernel
theorem gram41 : ∀ j : Idx, safeEntry 41 j = true := by decide +kernel
theorem gram42 : ∀ j : Idx, safeEntry 42 j = true := by decide +kernel
theorem gram43 : ∀ j : Idx, safeEntry 43 j = true := by decide +kernel
theorem gram44 : ∀ j : Idx, safeEntry 44 j = true := by decide +kernel
theorem gram45 : ∀ j : Idx, safeEntry 45 j = true := by decide +kernel
theorem gram46 : ∀ j : Idx, safeEntry 46 j = true := by decide +kernel
theorem gram47 : ∀ j : Idx, safeEntry 47 j = true := by decide +kernel
end Kinetic.Uniform.Grid.Fast.VI
