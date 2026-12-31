import VIByCase
import VIBy1
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem slot_1 : ∀ w : Fin 79, vectorT (get true) 1 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 1) :=
  check79 (fun w => vectorT (get true) 1 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 1))
    cuA_1
    cuB_1
    cuC_1
    cuAA_1
    cuAB_1
    cuAC_1
    cuBA_1
    cuBB_1
    cuBC_1
    cuCA_1
    cuCB_1
    cuAAA_1
    cuAAB_1
    cuAAC_1
    cuABA_1
    cuABB_1
    cuABC_1
    cuACA_1
    cuACB_1
    cuBAA_1
    cuBAB_1
    cuBAC_1
    cuBBA_1
    cuBBB_1
    cuBBC_1
    cuBCA_1
    cuBCB_1
    cuCAA_1
    cuCAB_1
    cuCBA_1
    cuCBB_1
    cuAAAA_1
    cuAAAB_1
    cuAAAC_1
    cuAABA_1
    cuAABB_1
    cuAABC_1
    cuAACA_1
    cuAACB_1
    cuABAA_1
    cuABAB_1
    cuABAC_1
    cuABBA_1
    cuABBB_1
    cuABBC_1
    cuABCA_1
    cuABCB_1
    cuACAA_1
    cuACAB_1
    cuACBA_1
    cuACBB_1
    cuBAAA_1
    cuBAAB_1
    cuBAAC_1
    cuBABA_1
    cuBABB_1
    cuBABC_1
    cuBACA_1
    cuBACB_1
    cuBBAA_1
    cuBBAB_1
    cuBBAC_1
    cuBBBA_1
    cuBBBB_1
    cuBBBC_1
    cuBBCA_1
    cuBBCB_1
    cuBCAA_1
    cuBCAB_1
    cuBCBA_1
    cuBCBB_1
    cuCAAA_1
    cuCAAB_1
    cuCABA_1
    cuCABB_1
    cuCBAA_1
    cuCBAB_1
    cuCBBA_1
    cuCBBB_1
end Kinetic.Uniform.Grid.Fast.VI
