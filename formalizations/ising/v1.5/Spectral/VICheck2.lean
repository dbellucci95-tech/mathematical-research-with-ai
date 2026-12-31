import VIByCase
import VIBy2
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem slot_2 : ∀ w : Fin 79, vectorT (get true) 2 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 2) :=
  check79 (fun w => vectorT (get true) 2 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 2))
    cuA_2
    cuB_2
    cuC_2
    cuAA_2
    cuAB_2
    cuAC_2
    cuBA_2
    cuBB_2
    cuBC_2
    cuCA_2
    cuCB_2
    cuAAA_2
    cuAAB_2
    cuAAC_2
    cuABA_2
    cuABB_2
    cuABC_2
    cuACA_2
    cuACB_2
    cuBAA_2
    cuBAB_2
    cuBAC_2
    cuBBA_2
    cuBBB_2
    cuBBC_2
    cuBCA_2
    cuBCB_2
    cuCAA_2
    cuCAB_2
    cuCBA_2
    cuCBB_2
    cuAAAA_2
    cuAAAB_2
    cuAAAC_2
    cuAABA_2
    cuAABB_2
    cuAABC_2
    cuAACA_2
    cuAACB_2
    cuABAA_2
    cuABAB_2
    cuABAC_2
    cuABBA_2
    cuABBB_2
    cuABBC_2
    cuABCA_2
    cuABCB_2
    cuACAA_2
    cuACAB_2
    cuACBA_2
    cuACBB_2
    cuBAAA_2
    cuBAAB_2
    cuBAAC_2
    cuBABA_2
    cuBABB_2
    cuBABC_2
    cuBACA_2
    cuBACB_2
    cuBBAA_2
    cuBBAB_2
    cuBBAC_2
    cuBBBA_2
    cuBBBB_2
    cuBBBC_2
    cuBBCA_2
    cuBBCB_2
    cuBCAA_2
    cuBCAB_2
    cuBCBA_2
    cuBCBB_2
    cuCAAA_2
    cuCAAB_2
    cuCABA_2
    cuCABB_2
    cuCBAA_2
    cuCBAB_2
    cuCBBA_2
    cuCBBB_2
end Kinetic.Uniform.Grid.Fast.VI
