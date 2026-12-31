import VIVectorsO
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem margin0 : ∀ i : Fin vs0.length, ∀ k : Slot false 0,
    |(rd (vs0.get i) ((block false 0).get k) : ℤ) - stored columns0 i.val k.val| ≤ 38 := by decide +kernel
theorem margin1 : ∀ i : Fin vs1.length, ∀ k : Slot false 1,
    |(rd (vs1.get i) ((block false 1).get k) : ℤ) - stored columns1 i.val k.val| ≤ 38 := by decide +kernel
theorem margin2 : ∀ i : Fin vs2.length, ∀ k : Slot false 2,
    |(rd (vs2.get i) ((block false 2).get k) : ℤ) - stored columns2 i.val k.val| ≤ 38 := by decide +kernel
theorem margin3 : ∀ i : Fin vs3.length, ∀ k : Slot false 3,
    |(rd (vs3.get i) ((block false 3).get k) : ℤ) - stored columns3 i.val k.val| ≤ 38 := by decide +kernel
theorem margin4 : ∀ i : Fin vs4.length, ∀ k : Slot false 4,
    |(rd (vs4.get i) ((block false 4).get k) : ℤ) - stored columns4 i.val k.val| ≤ 38 := by decide +kernel
theorem margin5 : ∀ i : Fin vs5.length, ∀ k : Slot false 5,
    |(rd (vs5.get i) ((block false 5).get k) : ℤ) - stored columns5 i.val k.val| ≤ 38 := by decide +kernel
theorem margin6 : ∀ i : Fin vs6.length, ∀ k : Slot false 6,
    |(rd (vs6.get i) ((block false 6).get k) : ℤ) - stored columns6 i.val k.val| ≤ 38 := by decide +kernel
theorem margin7 : ∀ i : Fin vs7.length, ∀ k : Slot true 0,
    |(rd (vs7.get i) ((block true 0).get k) : ℤ) - stored columns7 i.val k.val| ≤ 38 := by decide +kernel
theorem margin8 : ∀ i : Fin vs8.length, ∀ k : Slot true 1,
    |(rd (vs8.get i) ((block true 1).get k) : ℤ) - stored columns8 i.val k.val| ≤ 38 := by decide +kernel
theorem margin9 : ∀ i : Fin vs9.length, ∀ k : Slot true 2,
    |(rd (vs9.get i) ((block true 2).get k) : ℤ) - stored columns9 i.val k.val| ≤ 38 := by decide +kernel
theorem margin10 : ∀ i : Fin vs10.length, ∀ k : Slot true 3,
    |(rd (vs10.get i) ((block true 3).get k) : ℤ) - stored columns10 i.val k.val| ≤ 38 := by decide +kernel
theorem margin11 : ∀ i : Fin vs11.length, ∀ k : Slot true 4,
    |(rd (vs11.get i) ((block true 4).get k) : ℤ) - stored columns11 i.val k.val| ≤ 38 := by decide +kernel
theorem margin12 : ∀ i : Fin vs12.length, ∀ k : Slot true 5,
    |(rd (vs12.get i) ((block true 5).get k) : ℤ) - stored columns12 i.val k.val| ≤ 38 := by decide +kernel
theorem margin13 : ∀ i : Fin vs13.length, ∀ k : Slot true 6,
    |(rd (vs13.get i) ((block true 6).get k) : ℤ) - stored columns13 i.val k.val| ≤ 38 := by decide +kernel
end Kinetic.Uniform.Grid.Fast.VI
