import VIProofRA
import VIProofRB
import VIProofRC
import VIEntries
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem cu_1 : vectorT (get true) 1 [] = rd u_1 := empty true 1
theorem huA_1 : ok (step rRA u_1) uA_1 = true := by decide +kernel
theorem cuA_1 : vectorT (get true) 1 [.A] = rd uA_1 := extend .A expRA cu_1 _ huA_1
theorem huB_1 : ok (step rRB u_1) uB_1 = true := by decide +kernel
theorem cuB_1 : vectorT (get true) 1 [.B] = rd uB_1 := extend .B expRB cu_1 _ huB_1
theorem huC_1 : ok (step rRC u_1) uC_1 = true := by decide +kernel
theorem cuC_1 : vectorT (get true) 1 [.C] = rd uC_1 := extend .C expRC cu_1 _ huC_1
theorem huAA_1 : ok (step rRA uA_1) uAA_1 = true := by decide +kernel
theorem cuAA_1 : vectorT (get true) 1 [.A,.A] = rd uAA_1 := extend .A expRA cuA_1 _ huAA_1
theorem huAB_1 : ok (step rRA uB_1) uAB_1 = true := by decide +kernel
theorem cuAB_1 : vectorT (get true) 1 [.A,.B] = rd uAB_1 := extend .A expRA cuB_1 _ huAB_1
theorem huAC_1 : ok (step rRA uC_1) uAC_1 = true := by decide +kernel
theorem cuAC_1 : vectorT (get true) 1 [.A,.C] = rd uAC_1 := extend .A expRA cuC_1 _ huAC_1
theorem huBA_1 : ok (step rRB uA_1) uBA_1 = true := by decide +kernel
theorem cuBA_1 : vectorT (get true) 1 [.B,.A] = rd uBA_1 := extend .B expRB cuA_1 _ huBA_1
theorem huBB_1 : ok (step rRB uB_1) uBB_1 = true := by decide +kernel
theorem cuBB_1 : vectorT (get true) 1 [.B,.B] = rd uBB_1 := extend .B expRB cuB_1 _ huBB_1
theorem huBC_1 : ok (step rRB uC_1) uBC_1 = true := by decide +kernel
theorem cuBC_1 : vectorT (get true) 1 [.B,.C] = rd uBC_1 := extend .B expRB cuC_1 _ huBC_1
theorem huCA_1 : ok (step rRC uA_1) uCA_1 = true := by decide +kernel
theorem cuCA_1 : vectorT (get true) 1 [.C,.A] = rd uCA_1 := extend .C expRC cuA_1 _ huCA_1
theorem huCB_1 : ok (step rRC uB_1) uCB_1 = true := by decide +kernel
theorem cuCB_1 : vectorT (get true) 1 [.C,.B] = rd uCB_1 := extend .C expRC cuB_1 _ huCB_1
theorem huAAA_1 : ok (step rRA uAA_1) uAAA_1 = true := by decide +kernel
theorem cuAAA_1 : vectorT (get true) 1 [.A,.A,.A] = rd uAAA_1 := extend .A expRA cuAA_1 _ huAAA_1
theorem huAAB_1 : ok (step rRA uAB_1) uAAB_1 = true := by decide +kernel
theorem cuAAB_1 : vectorT (get true) 1 [.A,.A,.B] = rd uAAB_1 := extend .A expRA cuAB_1 _ huAAB_1
theorem huAAC_1 : ok (step rRA uAC_1) uAAC_1 = true := by decide +kernel
theorem cuAAC_1 : vectorT (get true) 1 [.A,.A,.C] = rd uAAC_1 := extend .A expRA cuAC_1 _ huAAC_1
theorem huABA_1 : ok (step rRA uBA_1) uABA_1 = true := by decide +kernel
theorem cuABA_1 : vectorT (get true) 1 [.A,.B,.A] = rd uABA_1 := extend .A expRA cuBA_1 _ huABA_1
theorem huABB_1 : ok (step rRA uBB_1) uABB_1 = true := by decide +kernel
theorem cuABB_1 : vectorT (get true) 1 [.A,.B,.B] = rd uABB_1 := extend .A expRA cuBB_1 _ huABB_1
theorem huABC_1 : ok (step rRA uBC_1) uABC_1 = true := by decide +kernel
theorem cuABC_1 : vectorT (get true) 1 [.A,.B,.C] = rd uABC_1 := extend .A expRA cuBC_1 _ huABC_1
theorem huACA_1 : ok (step rRA uCA_1) uACA_1 = true := by decide +kernel
theorem cuACA_1 : vectorT (get true) 1 [.A,.C,.A] = rd uACA_1 := extend .A expRA cuCA_1 _ huACA_1
theorem huACB_1 : ok (step rRA uCB_1) uACB_1 = true := by decide +kernel
theorem cuACB_1 : vectorT (get true) 1 [.A,.C,.B] = rd uACB_1 := extend .A expRA cuCB_1 _ huACB_1
theorem huBAA_1 : ok (step rRB uAA_1) uBAA_1 = true := by decide +kernel
theorem cuBAA_1 : vectorT (get true) 1 [.B,.A,.A] = rd uBAA_1 := extend .B expRB cuAA_1 _ huBAA_1
theorem huBAB_1 : ok (step rRB uAB_1) uBAB_1 = true := by decide +kernel
theorem cuBAB_1 : vectorT (get true) 1 [.B,.A,.B] = rd uBAB_1 := extend .B expRB cuAB_1 _ huBAB_1
theorem huBAC_1 : ok (step rRB uAC_1) uBAC_1 = true := by decide +kernel
theorem cuBAC_1 : vectorT (get true) 1 [.B,.A,.C] = rd uBAC_1 := extend .B expRB cuAC_1 _ huBAC_1
theorem huBBA_1 : ok (step rRB uBA_1) uBBA_1 = true := by decide +kernel
theorem cuBBA_1 : vectorT (get true) 1 [.B,.B,.A] = rd uBBA_1 := extend .B expRB cuBA_1 _ huBBA_1
theorem huBBB_1 : ok (step rRB uBB_1) uBBB_1 = true := by decide +kernel
theorem cuBBB_1 : vectorT (get true) 1 [.B,.B,.B] = rd uBBB_1 := extend .B expRB cuBB_1 _ huBBB_1
theorem huBBC_1 : ok (step rRB uBC_1) uBBC_1 = true := by decide +kernel
theorem cuBBC_1 : vectorT (get true) 1 [.B,.B,.C] = rd uBBC_1 := extend .B expRB cuBC_1 _ huBBC_1
theorem huBCA_1 : ok (step rRB uCA_1) uBCA_1 = true := by decide +kernel
theorem cuBCA_1 : vectorT (get true) 1 [.B,.C,.A] = rd uBCA_1 := extend .B expRB cuCA_1 _ huBCA_1
theorem huBCB_1 : ok (step rRB uCB_1) uBCB_1 = true := by decide +kernel
theorem cuBCB_1 : vectorT (get true) 1 [.B,.C,.B] = rd uBCB_1 := extend .B expRB cuCB_1 _ huBCB_1
theorem huCAA_1 : ok (step rRC uAA_1) uCAA_1 = true := by decide +kernel
theorem cuCAA_1 : vectorT (get true) 1 [.C,.A,.A] = rd uCAA_1 := extend .C expRC cuAA_1 _ huCAA_1
theorem huCAB_1 : ok (step rRC uAB_1) uCAB_1 = true := by decide +kernel
theorem cuCAB_1 : vectorT (get true) 1 [.C,.A,.B] = rd uCAB_1 := extend .C expRC cuAB_1 _ huCAB_1
theorem huCBA_1 : ok (step rRC uBA_1) uCBA_1 = true := by decide +kernel
theorem cuCBA_1 : vectorT (get true) 1 [.C,.B,.A] = rd uCBA_1 := extend .C expRC cuBA_1 _ huCBA_1
theorem huCBB_1 : ok (step rRC uBB_1) uCBB_1 = true := by decide +kernel
theorem cuCBB_1 : vectorT (get true) 1 [.C,.B,.B] = rd uCBB_1 := extend .C expRC cuBB_1 _ huCBB_1
theorem huAAAA_1 : ok (step rRA uAAA_1) uAAAA_1 = true := by decide +kernel
theorem cuAAAA_1 : vectorT (get true) 1 [.A,.A,.A,.A] = rd uAAAA_1 := extend .A expRA cuAAA_1 _ huAAAA_1
theorem huAAAB_1 : ok (step rRA uAAB_1) uAAAB_1 = true := by decide +kernel
theorem cuAAAB_1 : vectorT (get true) 1 [.A,.A,.A,.B] = rd uAAAB_1 := extend .A expRA cuAAB_1 _ huAAAB_1
theorem huAAAC_1 : ok (step rRA uAAC_1) uAAAC_1 = true := by decide +kernel
theorem cuAAAC_1 : vectorT (get true) 1 [.A,.A,.A,.C] = rd uAAAC_1 := extend .A expRA cuAAC_1 _ huAAAC_1
theorem huAABA_1 : ok (step rRA uABA_1) uAABA_1 = true := by decide +kernel
theorem cuAABA_1 : vectorT (get true) 1 [.A,.A,.B,.A] = rd uAABA_1 := extend .A expRA cuABA_1 _ huAABA_1
theorem huAABB_1 : ok (step rRA uABB_1) uAABB_1 = true := by decide +kernel
theorem cuAABB_1 : vectorT (get true) 1 [.A,.A,.B,.B] = rd uAABB_1 := extend .A expRA cuABB_1 _ huAABB_1
theorem huAABC_1 : ok (step rRA uABC_1) uAABC_1 = true := by decide +kernel
theorem cuAABC_1 : vectorT (get true) 1 [.A,.A,.B,.C] = rd uAABC_1 := extend .A expRA cuABC_1 _ huAABC_1
theorem huAACA_1 : ok (step rRA uACA_1) uAACA_1 = true := by decide +kernel
theorem cuAACA_1 : vectorT (get true) 1 [.A,.A,.C,.A] = rd uAACA_1 := extend .A expRA cuACA_1 _ huAACA_1
theorem huAACB_1 : ok (step rRA uACB_1) uAACB_1 = true := by decide +kernel
theorem cuAACB_1 : vectorT (get true) 1 [.A,.A,.C,.B] = rd uAACB_1 := extend .A expRA cuACB_1 _ huAACB_1
theorem huABAA_1 : ok (step rRA uBAA_1) uABAA_1 = true := by decide +kernel
theorem cuABAA_1 : vectorT (get true) 1 [.A,.B,.A,.A] = rd uABAA_1 := extend .A expRA cuBAA_1 _ huABAA_1
theorem huABAB_1 : ok (step rRA uBAB_1) uABAB_1 = true := by decide +kernel
theorem cuABAB_1 : vectorT (get true) 1 [.A,.B,.A,.B] = rd uABAB_1 := extend .A expRA cuBAB_1 _ huABAB_1
theorem huABAC_1 : ok (step rRA uBAC_1) uABAC_1 = true := by decide +kernel
theorem cuABAC_1 : vectorT (get true) 1 [.A,.B,.A,.C] = rd uABAC_1 := extend .A expRA cuBAC_1 _ huABAC_1
theorem huABBA_1 : ok (step rRA uBBA_1) uABBA_1 = true := by decide +kernel
theorem cuABBA_1 : vectorT (get true) 1 [.A,.B,.B,.A] = rd uABBA_1 := extend .A expRA cuBBA_1 _ huABBA_1
theorem huABBB_1 : ok (step rRA uBBB_1) uABBB_1 = true := by decide +kernel
theorem cuABBB_1 : vectorT (get true) 1 [.A,.B,.B,.B] = rd uABBB_1 := extend .A expRA cuBBB_1 _ huABBB_1
theorem huABBC_1 : ok (step rRA uBBC_1) uABBC_1 = true := by decide +kernel
theorem cuABBC_1 : vectorT (get true) 1 [.A,.B,.B,.C] = rd uABBC_1 := extend .A expRA cuBBC_1 _ huABBC_1
theorem huABCA_1 : ok (step rRA uBCA_1) uABCA_1 = true := by decide +kernel
theorem cuABCA_1 : vectorT (get true) 1 [.A,.B,.C,.A] = rd uABCA_1 := extend .A expRA cuBCA_1 _ huABCA_1
theorem huABCB_1 : ok (step rRA uBCB_1) uABCB_1 = true := by decide +kernel
theorem cuABCB_1 : vectorT (get true) 1 [.A,.B,.C,.B] = rd uABCB_1 := extend .A expRA cuBCB_1 _ huABCB_1
theorem huACAA_1 : ok (step rRA uCAA_1) uACAA_1 = true := by decide +kernel
theorem cuACAA_1 : vectorT (get true) 1 [.A,.C,.A,.A] = rd uACAA_1 := extend .A expRA cuCAA_1 _ huACAA_1
theorem huACAB_1 : ok (step rRA uCAB_1) uACAB_1 = true := by decide +kernel
theorem cuACAB_1 : vectorT (get true) 1 [.A,.C,.A,.B] = rd uACAB_1 := extend .A expRA cuCAB_1 _ huACAB_1
theorem huACBA_1 : ok (step rRA uCBA_1) uACBA_1 = true := by decide +kernel
theorem cuACBA_1 : vectorT (get true) 1 [.A,.C,.B,.A] = rd uACBA_1 := extend .A expRA cuCBA_1 _ huACBA_1
theorem huACBB_1 : ok (step rRA uCBB_1) uACBB_1 = true := by decide +kernel
theorem cuACBB_1 : vectorT (get true) 1 [.A,.C,.B,.B] = rd uACBB_1 := extend .A expRA cuCBB_1 _ huACBB_1
theorem huBAAA_1 : ok (step rRB uAAA_1) uBAAA_1 = true := by decide +kernel
theorem cuBAAA_1 : vectorT (get true) 1 [.B,.A,.A,.A] = rd uBAAA_1 := extend .B expRB cuAAA_1 _ huBAAA_1
theorem huBAAB_1 : ok (step rRB uAAB_1) uBAAB_1 = true := by decide +kernel
theorem cuBAAB_1 : vectorT (get true) 1 [.B,.A,.A,.B] = rd uBAAB_1 := extend .B expRB cuAAB_1 _ huBAAB_1
theorem huBAAC_1 : ok (step rRB uAAC_1) uBAAC_1 = true := by decide +kernel
theorem cuBAAC_1 : vectorT (get true) 1 [.B,.A,.A,.C] = rd uBAAC_1 := extend .B expRB cuAAC_1 _ huBAAC_1
theorem huBABA_1 : ok (step rRB uABA_1) uBABA_1 = true := by decide +kernel
theorem cuBABA_1 : vectorT (get true) 1 [.B,.A,.B,.A] = rd uBABA_1 := extend .B expRB cuABA_1 _ huBABA_1
theorem huBABB_1 : ok (step rRB uABB_1) uBABB_1 = true := by decide +kernel
theorem cuBABB_1 : vectorT (get true) 1 [.B,.A,.B,.B] = rd uBABB_1 := extend .B expRB cuABB_1 _ huBABB_1
theorem huBABC_1 : ok (step rRB uABC_1) uBABC_1 = true := by decide +kernel
theorem cuBABC_1 : vectorT (get true) 1 [.B,.A,.B,.C] = rd uBABC_1 := extend .B expRB cuABC_1 _ huBABC_1
theorem huBACA_1 : ok (step rRB uACA_1) uBACA_1 = true := by decide +kernel
theorem cuBACA_1 : vectorT (get true) 1 [.B,.A,.C,.A] = rd uBACA_1 := extend .B expRB cuACA_1 _ huBACA_1
theorem huBACB_1 : ok (step rRB uACB_1) uBACB_1 = true := by decide +kernel
theorem cuBACB_1 : vectorT (get true) 1 [.B,.A,.C,.B] = rd uBACB_1 := extend .B expRB cuACB_1 _ huBACB_1
theorem huBBAA_1 : ok (step rRB uBAA_1) uBBAA_1 = true := by decide +kernel
theorem cuBBAA_1 : vectorT (get true) 1 [.B,.B,.A,.A] = rd uBBAA_1 := extend .B expRB cuBAA_1 _ huBBAA_1
theorem huBBAB_1 : ok (step rRB uBAB_1) uBBAB_1 = true := by decide +kernel
theorem cuBBAB_1 : vectorT (get true) 1 [.B,.B,.A,.B] = rd uBBAB_1 := extend .B expRB cuBAB_1 _ huBBAB_1
theorem huBBAC_1 : ok (step rRB uBAC_1) uBBAC_1 = true := by decide +kernel
theorem cuBBAC_1 : vectorT (get true) 1 [.B,.B,.A,.C] = rd uBBAC_1 := extend .B expRB cuBAC_1 _ huBBAC_1
theorem huBBBA_1 : ok (step rRB uBBA_1) uBBBA_1 = true := by decide +kernel
theorem cuBBBA_1 : vectorT (get true) 1 [.B,.B,.B,.A] = rd uBBBA_1 := extend .B expRB cuBBA_1 _ huBBBA_1
theorem huBBBB_1 : ok (step rRB uBBB_1) uBBBB_1 = true := by decide +kernel
theorem cuBBBB_1 : vectorT (get true) 1 [.B,.B,.B,.B] = rd uBBBB_1 := extend .B expRB cuBBB_1 _ huBBBB_1
theorem huBBBC_1 : ok (step rRB uBBC_1) uBBBC_1 = true := by decide +kernel
theorem cuBBBC_1 : vectorT (get true) 1 [.B,.B,.B,.C] = rd uBBBC_1 := extend .B expRB cuBBC_1 _ huBBBC_1
theorem huBBCA_1 : ok (step rRB uBCA_1) uBBCA_1 = true := by decide +kernel
theorem cuBBCA_1 : vectorT (get true) 1 [.B,.B,.C,.A] = rd uBBCA_1 := extend .B expRB cuBCA_1 _ huBBCA_1
theorem huBBCB_1 : ok (step rRB uBCB_1) uBBCB_1 = true := by decide +kernel
theorem cuBBCB_1 : vectorT (get true) 1 [.B,.B,.C,.B] = rd uBBCB_1 := extend .B expRB cuBCB_1 _ huBBCB_1
theorem huBCAA_1 : ok (step rRB uCAA_1) uBCAA_1 = true := by decide +kernel
theorem cuBCAA_1 : vectorT (get true) 1 [.B,.C,.A,.A] = rd uBCAA_1 := extend .B expRB cuCAA_1 _ huBCAA_1
theorem huBCAB_1 : ok (step rRB uCAB_1) uBCAB_1 = true := by decide +kernel
theorem cuBCAB_1 : vectorT (get true) 1 [.B,.C,.A,.B] = rd uBCAB_1 := extend .B expRB cuCAB_1 _ huBCAB_1
theorem huBCBA_1 : ok (step rRB uCBA_1) uBCBA_1 = true := by decide +kernel
theorem cuBCBA_1 : vectorT (get true) 1 [.B,.C,.B,.A] = rd uBCBA_1 := extend .B expRB cuCBA_1 _ huBCBA_1
theorem huBCBB_1 : ok (step rRB uCBB_1) uBCBB_1 = true := by decide +kernel
theorem cuBCBB_1 : vectorT (get true) 1 [.B,.C,.B,.B] = rd uBCBB_1 := extend .B expRB cuCBB_1 _ huBCBB_1
theorem huCAAA_1 : ok (step rRC uAAA_1) uCAAA_1 = true := by decide +kernel
theorem cuCAAA_1 : vectorT (get true) 1 [.C,.A,.A,.A] = rd uCAAA_1 := extend .C expRC cuAAA_1 _ huCAAA_1
theorem huCAAB_1 : ok (step rRC uAAB_1) uCAAB_1 = true := by decide +kernel
theorem cuCAAB_1 : vectorT (get true) 1 [.C,.A,.A,.B] = rd uCAAB_1 := extend .C expRC cuAAB_1 _ huCAAB_1
theorem huCABA_1 : ok (step rRC uABA_1) uCABA_1 = true := by decide +kernel
theorem cuCABA_1 : vectorT (get true) 1 [.C,.A,.B,.A] = rd uCABA_1 := extend .C expRC cuABA_1 _ huCABA_1
theorem huCABB_1 : ok (step rRC uABB_1) uCABB_1 = true := by decide +kernel
theorem cuCABB_1 : vectorT (get true) 1 [.C,.A,.B,.B] = rd uCABB_1 := extend .C expRC cuABB_1 _ huCABB_1
theorem huCBAA_1 : ok (step rRC uBAA_1) uCBAA_1 = true := by decide +kernel
theorem cuCBAA_1 : vectorT (get true) 1 [.C,.B,.A,.A] = rd uCBAA_1 := extend .C expRC cuBAA_1 _ huCBAA_1
theorem huCBAB_1 : ok (step rRC uBAB_1) uCBAB_1 = true := by decide +kernel
theorem cuCBAB_1 : vectorT (get true) 1 [.C,.B,.A,.B] = rd uCBAB_1 := extend .C expRC cuBAB_1 _ huCBAB_1
theorem huCBBA_1 : ok (step rRC uBBA_1) uCBBA_1 = true := by decide +kernel
theorem cuCBBA_1 : vectorT (get true) 1 [.C,.B,.B,.A] = rd uCBBA_1 := extend .C expRC cuBBA_1 _ huCBBA_1
theorem huCBBB_1 : ok (step rRC uBBB_1) uCBBB_1 = true := by decide +kernel
theorem cuCBBB_1 : vectorT (get true) 1 [.C,.B,.B,.B] = rd uCBBB_1 := extend .C expRC cuBBB_1 _ huCBBB_1
end Kinetic.Uniform.Grid.Fast.VI
