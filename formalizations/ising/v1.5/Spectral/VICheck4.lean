import VIByCase
import VIBy4
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem slot_4 : ∀ w : Fin 79, vectorT (get true) 4 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 4) :=
  check79 (fun w => vectorT (get true) 4 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 4))
    cuA_4
    cuB_4
    cuC_4
    cuAA_4
    cuAB_4
    cuAC_4
    cuBA_4
    cuBB_4
    cuBC_4
    cuCA_4
    cuCB_4
    cuAAA_4
    cuAAB_4
    cuAAC_4
    cuABA_4
    cuABB_4
    cuABC_4
    cuACA_4
    cuACB_4
    cuBAA_4
    cuBAB_4
    cuBAC_4
    cuBBA_4
    cuBBB_4
    cuBBC_4
    cuBCA_4
    cuBCB_4
    cuCAA_4
    cuCAB_4
    cuCBA_4
    cuCBB_4
    cuAAAA_4
    cuAAAB_4
    cuAAAC_4
    cuAABA_4
    cuAABB_4
    cuAABC_4
    cuAACA_4
    cuAACB_4
    cuABAA_4
    cuABAB_4
    cuABAC_4
    cuABBA_4
    cuABBB_4
    cuABBC_4
    cuABCA_4
    cuABCB_4
    cuACAA_4
    cuACAB_4
    cuACBA_4
    cuACBB_4
    cuBAAA_4
    cuBAAB_4
    cuBAAC_4
    cuBABA_4
    cuBABB_4
    cuBABC_4
    cuBACA_4
    cuBACB_4
    cuBBAA_4
    cuBBAB_4
    cuBBAC_4
    cuBBBA_4
    cuBBBB_4
    cuBBBC_4
    cuBBCA_4
    cuBBCB_4
    cuBCAA_4
    cuBCAB_4
    cuBCBA_4
    cuBCBB_4
    cuCAAA_4
    cuCAAB_4
    cuCABA_4
    cuCABB_4
    cuCBAA_4
    cuCBAB_4
    cuCBBA_4
    cuCBBB_4
end Kinetic.Uniform.Grid.Fast.VI
