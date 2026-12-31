import VICeilingPart0
import VICeilingPart1

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem ceiling_bound : ∀ i j : Idx, |squareSum i j + (∑ k, topfac i k * topfac j k) -
    (if i=j then 31665897*10^47 else 0)| ≤ 10^38 := by
  have above : ∀ i j : Idx, i.val ≤ j.val → upperSpec i j :=
    exhaust (fun i => ∀ j, i.val ≤ j.val → upperSpec i j)
      ⟨ceilingRow0, ceilingRow1, ceilingRow2, ceilingRow3, ceilingRow4, ceilingRow5, ceilingRow6, ceilingRow7, ceilingRow8, ceilingRow9, ceilingRow10, ceilingRow11, ceilingRow12, ceilingRow13, ceilingRow14, ceilingRow15, ceilingRow16, ceilingRow17, ceilingRow18, ceilingRow19, ceilingRow20, ceilingRow21, ceilingRow22, ceilingRow23, ceilingRow24, ceilingRow25, ceilingRow26, ceilingRow27, ceilingRow28, ceilingRow29, ceilingRow30, ceilingRow31, ceilingRow32, ceilingRow33, ceilingRow34, ceilingRow35, ceilingRow36, ceilingRow37, ceilingRow38, ceilingRow39, ceilingRow40, ceilingRow41, ceilingRow42, ceilingRow43, ceilingRow44, ceilingRow45, ceilingRow46, ceilingRow47, ceilingRow48, ceilingRow49, ceilingRow50, ceilingRow51, ceilingRow52, ceilingRow53, ceilingRow54, ceilingRow55, ceilingRow56, ceilingRow57, ceilingRow58, ceilingRow59, ceilingRow60, ceilingRow61, ceilingRow62, ceilingRow63⟩
  intro i j
  rcases le_total i.val j.val with h|h
  · exact above i j h
  · exact upperSwap (above j i h)
end Kinetic.Uniform.Grid.Fast.VI
