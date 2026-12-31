import VIVectorsR
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem margin14 : ∀ i : Fin vs14.length, ∀ k : Slot false 0,
    |(rd (vs14.get i) ((block false 0).get k) : ℤ) - stored columns14 i.val k.val| ≤ 38 := by decide +kernel
theorem margin15 : ∀ i : Fin vs15.length, ∀ k : Slot false 1,
    |(rd (vs15.get i) ((block false 1).get k) : ℤ) - stored columns15 i.val k.val| ≤ 38 := by decide +kernel
theorem margin16 : ∀ i : Fin vs16.length, ∀ k : Slot false 2,
    |(rd (vs16.get i) ((block false 2).get k) : ℤ) - stored columns16 i.val k.val| ≤ 38 := by decide +kernel
theorem margin17 : ∀ i : Fin vs17.length, ∀ k : Slot false 3,
    |(rd (vs17.get i) ((block false 3).get k) : ℤ) - stored columns17 i.val k.val| ≤ 38 := by decide +kernel
theorem margin18 : ∀ i : Fin vs18.length, ∀ k : Slot false 4,
    |(rd (vs18.get i) ((block false 4).get k) : ℤ) - stored columns18 i.val k.val| ≤ 38 := by decide +kernel
theorem margin19 : ∀ i : Fin vs19.length, ∀ k : Slot false 5,
    |(rd (vs19.get i) ((block false 5).get k) : ℤ) - stored columns19 i.val k.val| ≤ 38 := by decide +kernel
theorem margin20 : ∀ i : Fin vs20.length, ∀ k : Slot false 6,
    |(rd (vs20.get i) ((block false 6).get k) : ℤ) - stored columns20 i.val k.val| ≤ 38 := by decide +kernel
theorem margin21 : ∀ i : Fin vs21.length, ∀ k : Slot true 0,
    |(rd (vs21.get i) ((block true 0).get k) : ℤ) - stored columns21 i.val k.val| ≤ 38 := by decide +kernel
theorem margin22 : ∀ i : Fin vs22.length, ∀ k : Slot true 1,
    |(rd (vs22.get i) ((block true 1).get k) : ℤ) - stored columns22 i.val k.val| ≤ 38 := by decide +kernel
theorem margin23 : ∀ i : Fin vs23.length, ∀ k : Slot true 2,
    |(rd (vs23.get i) ((block true 2).get k) : ℤ) - stored columns23 i.val k.val| ≤ 38 := by decide +kernel
theorem margin24 : ∀ i : Fin vs24.length, ∀ k : Slot true 3,
    |(rd (vs24.get i) ((block true 3).get k) : ℤ) - stored columns24 i.val k.val| ≤ 38 := by decide +kernel
theorem margin25 : ∀ i : Fin vs25.length, ∀ k : Slot true 4,
    |(rd (vs25.get i) ((block true 4).get k) : ℤ) - stored columns25 i.val k.val| ≤ 38 := by decide +kernel
theorem margin26 : ∀ i : Fin vs26.length, ∀ k : Slot true 5,
    |(rd (vs26.get i) ((block true 5).get k) : ℤ) - stored columns26 i.val k.val| ≤ 38 := by decide +kernel
theorem margin27 : ∀ i : Fin vs27.length, ∀ k : Slot true 6,
    |(rd (vs27.get i) ((block true 6).get k) : ℤ) - stored columns27 i.val k.val| ≤ 38 := by decide +kernel
theorem attained38 :
    |(rd (vs25.get ⟨12,by decide +kernel⟩) 51 : ℤ) - stored columns25 12 9| = 38 ∧
    (block true 4).get ⟨9,by decide +kernel⟩ = 51 ∧ rows25.get ⟨12,by decide +kernel⟩ = ([.B,.B,.B,.B],4) := by
  decide +kernel
end Kinetic.Uniform.Grid.Fast.VI
