import VIByCase
import VIBy6
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem slot_6 : ∀ w : Fin 79, vectorT (get true) 6 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 6) :=
  check79 (fun w => vectorT (get true) 6 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 6))
    cuA_6
    cuB_6
    cuC_6
    cuAA_6
    cuAB_6
    cuAC_6
    cuBA_6
    cuBB_6
    cuBC_6
    cuCA_6
    cuCB_6
    cuAAA_6
    cuAAB_6
    cuAAC_6
    cuABA_6
    cuABB_6
    cuABC_6
    cuACA_6
    cuACB_6
    cuBAA_6
    cuBAB_6
    cuBAC_6
    cuBBA_6
    cuBBB_6
    cuBBC_6
    cuBCA_6
    cuBCB_6
    cuCAA_6
    cuCAB_6
    cuCBA_6
    cuCBB_6
    cuAAAA_6
    cuAAAB_6
    cuAAAC_6
    cuAABA_6
    cuAABB_6
    cuAABC_6
    cuAACA_6
    cuAACB_6
    cuABAA_6
    cuABAB_6
    cuABAC_6
    cuABBA_6
    cuABBB_6
    cuABBC_6
    cuABCA_6
    cuABCB_6
    cuACAA_6
    cuACAB_6
    cuACBA_6
    cuACBB_6
    cuBAAA_6
    cuBAAB_6
    cuBAAC_6
    cuBABA_6
    cuBABB_6
    cuBABC_6
    cuBACA_6
    cuBACB_6
    cuBBAA_6
    cuBBAB_6
    cuBBAC_6
    cuBBBA_6
    cuBBBB_6
    cuBBBC_6
    cuBBCA_6
    cuBBCB_6
    cuBCAA_6
    cuBCAB_6
    cuBCBA_6
    cuBCBB_6
    cuCAAA_6
    cuCAAB_6
    cuCABA_6
    cuCABB_6
    cuCBAA_6
    cuCBAB_6
    cuCBBA_6
    cuCBBB_6
end Kinetic.Uniform.Grid.Fast.VI
