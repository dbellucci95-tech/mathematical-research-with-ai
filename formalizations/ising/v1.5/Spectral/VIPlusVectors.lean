import VICheck0
import VICheck1
import VICheck2
import VICheck3
import VICheck4
import VICheck5
import VICheck6
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem rows553_eq : ∀ (w : Fin 79) (t : Fin 7), vectorT (get true) t ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w t) := by
  intro w
  exact check7 (fun t => vectorT (get true) t ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w t))
    (slot_0 w)
    (slot_1 w)
    (slot_2 w)
    (slot_3 w)
    (slot_4 w)
    (slot_5 w)
    (slot_6 w)
end Kinetic.Uniform.Grid.Fast.VI
