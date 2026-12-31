import VIByCase
import VIBy0
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem slot_0 : ∀ w : Fin 79, vectorT (get true) 0 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 0) :=
  check79 (fun w => vectorT (get true) 0 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 0))
    cuA_0
    cuB_0
    cuC_0
    cuAA_0
    cuAB_0
    cuAC_0
    cuBA_0
    cuBB_0
    cuBC_0
    cuCA_0
    cuCB_0
    cuAAA_0
    cuAAB_0
    cuAAC_0
    cuABA_0
    cuABB_0
    cuABC_0
    cuACA_0
    cuACB_0
    cuBAA_0
    cuBAB_0
    cuBAC_0
    cuBBA_0
    cuBBB_0
    cuBBC_0
    cuBCA_0
    cuBCB_0
    cuCAA_0
    cuCAB_0
    cuCBA_0
    cuCBB_0
    cuAAAA_0
    cuAAAB_0
    cuAAAC_0
    cuAABA_0
    cuAABB_0
    cuAABC_0
    cuAACA_0
    cuAACB_0
    cuABAA_0
    cuABAB_0
    cuABAC_0
    cuABBA_0
    cuABBB_0
    cuABBC_0
    cuABCA_0
    cuABCB_0
    cuACAA_0
    cuACAB_0
    cuACBA_0
    cuACBB_0
    cuBAAA_0
    cuBAAB_0
    cuBAAC_0
    cuBABA_0
    cuBABB_0
    cuBABC_0
    cuBACA_0
    cuBACB_0
    cuBBAA_0
    cuBBAB_0
    cuBBAC_0
    cuBBBA_0
    cuBBBB_0
    cuBBBC_0
    cuBBCA_0
    cuBBCB_0
    cuBCAA_0
    cuBCAB_0
    cuBCBA_0
    cuBCBB_0
    cuCAAA_0
    cuCAAB_0
    cuCABA_0
    cuCABB_0
    cuCBAA_0
    cuCBAB_0
    cuCBBA_0
    cuCBBB_0
end Kinetic.Uniform.Grid.Fast.VI
