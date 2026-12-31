import VIByCase
import VIBy3
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem slot_3 : ∀ w : Fin 79, vectorT (get true) 3 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 3) :=
  check79 (fun w => vectorT (get true) 3 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 3))
    cuA_3
    cuB_3
    cuC_3
    cuAA_3
    cuAB_3
    cuAC_3
    cuBA_3
    cuBB_3
    cuBC_3
    cuCA_3
    cuCB_3
    cuAAA_3
    cuAAB_3
    cuAAC_3
    cuABA_3
    cuABB_3
    cuABC_3
    cuACA_3
    cuACB_3
    cuBAA_3
    cuBAB_3
    cuBAC_3
    cuBBA_3
    cuBBB_3
    cuBBC_3
    cuBCA_3
    cuBCB_3
    cuCAA_3
    cuCAB_3
    cuCBA_3
    cuCBB_3
    cuAAAA_3
    cuAAAB_3
    cuAAAC_3
    cuAABA_3
    cuAABB_3
    cuAABC_3
    cuAACA_3
    cuAACB_3
    cuABAA_3
    cuABAB_3
    cuABAC_3
    cuABBA_3
    cuABBB_3
    cuABBC_3
    cuABCA_3
    cuABCB_3
    cuACAA_3
    cuACAB_3
    cuACBA_3
    cuACBB_3
    cuBAAA_3
    cuBAAB_3
    cuBAAC_3
    cuBABA_3
    cuBABB_3
    cuBABC_3
    cuBACA_3
    cuBACB_3
    cuBBAA_3
    cuBBAB_3
    cuBBAC_3
    cuBBBA_3
    cuBBBB_3
    cuBBBC_3
    cuBBCA_3
    cuBBCB_3
    cuBCAA_3
    cuBCAB_3
    cuBCBA_3
    cuBCBB_3
    cuCAAA_3
    cuCAAB_3
    cuCABA_3
    cuCABB_3
    cuCBAA_3
    cuCBAB_3
    cuCBBA_3
    cuCBBB_3
end Kinetic.Uniform.Grid.Fast.VI
