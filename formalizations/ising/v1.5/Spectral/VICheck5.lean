import VIByCase
import VIBy5
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem slot_5 : ∀ w : Fin 79, vectorT (get true) 5 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 5) :=
  check79 (fun w => vectorT (get true) 5 ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) = rd (rows553 w 5))
    cuA_5
    cuB_5
    cuC_5
    cuAA_5
    cuAB_5
    cuAC_5
    cuBA_5
    cuBB_5
    cuBC_5
    cuCA_5
    cuCB_5
    cuAAA_5
    cuAAB_5
    cuAAC_5
    cuABA_5
    cuABB_5
    cuABC_5
    cuACA_5
    cuACB_5
    cuBAA_5
    cuBAB_5
    cuBAC_5
    cuBBA_5
    cuBBB_5
    cuBBC_5
    cuBCA_5
    cuBCB_5
    cuCAA_5
    cuCAB_5
    cuCBA_5
    cuCBB_5
    cuAAAA_5
    cuAAAB_5
    cuAAAC_5
    cuAABA_5
    cuAABB_5
    cuAABC_5
    cuAACA_5
    cuAACB_5
    cuABAA_5
    cuABAB_5
    cuABAC_5
    cuABBA_5
    cuABBB_5
    cuABBC_5
    cuABCA_5
    cuABCB_5
    cuACAA_5
    cuACAB_5
    cuACBA_5
    cuACBB_5
    cuBAAA_5
    cuBAAB_5
    cuBAAC_5
    cuBABA_5
    cuBABB_5
    cuBABC_5
    cuBACA_5
    cuBACB_5
    cuBBAA_5
    cuBBAB_5
    cuBBAC_5
    cuBBBA_5
    cuBBBB_5
    cuBBBC_5
    cuBBCA_5
    cuBBCB_5
    cuBCAA_5
    cuBCAB_5
    cuBCBA_5
    cuBCBB_5
    cuCAAA_5
    cuCAAB_5
    cuCABA_5
    cuCABB_5
    cuCBAA_5
    cuCBAB_5
    cuCBBA_5
    cuCBBB_5
end Kinetic.Uniform.Grid.Fast.VI
