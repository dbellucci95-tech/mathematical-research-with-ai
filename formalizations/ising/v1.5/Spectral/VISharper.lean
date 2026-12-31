import VISharperPart0
import VISharperPart1

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem sharper_bound : ∀ i j : Idx, |squareSum i j - ((∑ k, sharper i k * sharper j k) +
    if i=j then 79*(20397^2-20395^2)*10^38 else 0)| ≤ 10^38 := by
  have above : ∀ i j : Idx, i.val ≤ j.val → rawSpec i j :=
    exhaust (fun i => ∀ j, i.val ≤ j.val → rawSpec i j)
      ⟨sharpRow0, sharpRow1, sharpRow2, sharpRow3, sharpRow4, sharpRow5, sharpRow6, sharpRow7, sharpRow8, sharpRow9, sharpRow10, sharpRow11, sharpRow12, sharpRow13, sharpRow14, sharpRow15, sharpRow16, sharpRow17, sharpRow18, sharpRow19, sharpRow20, sharpRow21, sharpRow22, sharpRow23, sharpRow24, sharpRow25, sharpRow26, sharpRow27, sharpRow28, sharpRow29, sharpRow30, sharpRow31, sharpRow32, sharpRow33, sharpRow34, sharpRow35, sharpRow36, sharpRow37, sharpRow38, sharpRow39, sharpRow40, sharpRow41, sharpRow42, sharpRow43, sharpRow44, sharpRow45, sharpRow46, sharpRow47, sharpRow48, sharpRow49, sharpRow50, sharpRow51, sharpRow52, sharpRow53, sharpRow54, sharpRow55, sharpRow56, sharpRow57, sharpRow58, sharpRow59, sharpRow60, sharpRow61, sharpRow62, sharpRow63⟩
  intro i j
  rcases le_total i.val j.val with h|h
  · exact above i j h
  · exact rawSwap (above j i h)
end Kinetic.Uniform.Grid.Fast.VI
