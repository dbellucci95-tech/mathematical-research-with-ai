import VIProofRA
import VIProofRB
import VIProofRC
import VIEntries
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem cu_6 : vectorT (get true) 6 [] = rd u_6 := empty true 6
theorem huA_6 : ok (step rRA u_6) uA_6 = true := by decide +kernel
theorem cuA_6 : vectorT (get true) 6 [.A] = rd uA_6 := extend .A expRA cu_6 _ huA_6
theorem huB_6 : ok (step rRB u_6) uB_6 = true := by decide +kernel
theorem cuB_6 : vectorT (get true) 6 [.B] = rd uB_6 := extend .B expRB cu_6 _ huB_6
theorem huC_6 : ok (step rRC u_6) uC_6 = true := by decide +kernel
theorem cuC_6 : vectorT (get true) 6 [.C] = rd uC_6 := extend .C expRC cu_6 _ huC_6
theorem huAA_6 : ok (step rRA uA_6) uAA_6 = true := by decide +kernel
theorem cuAA_6 : vectorT (get true) 6 [.A,.A] = rd uAA_6 := extend .A expRA cuA_6 _ huAA_6
theorem huAB_6 : ok (step rRA uB_6) uAB_6 = true := by decide +kernel
theorem cuAB_6 : vectorT (get true) 6 [.A,.B] = rd uAB_6 := extend .A expRA cuB_6 _ huAB_6
theorem huAC_6 : ok (step rRA uC_6) uAC_6 = true := by decide +kernel
theorem cuAC_6 : vectorT (get true) 6 [.A,.C] = rd uAC_6 := extend .A expRA cuC_6 _ huAC_6
theorem huBA_6 : ok (step rRB uA_6) uBA_6 = true := by decide +kernel
theorem cuBA_6 : vectorT (get true) 6 [.B,.A] = rd uBA_6 := extend .B expRB cuA_6 _ huBA_6
theorem huBB_6 : ok (step rRB uB_6) uBB_6 = true := by decide +kernel
theorem cuBB_6 : vectorT (get true) 6 [.B,.B] = rd uBB_6 := extend .B expRB cuB_6 _ huBB_6
theorem huBC_6 : ok (step rRB uC_6) uBC_6 = true := by decide +kernel
theorem cuBC_6 : vectorT (get true) 6 [.B,.C] = rd uBC_6 := extend .B expRB cuC_6 _ huBC_6
theorem huCA_6 : ok (step rRC uA_6) uCA_6 = true := by decide +kernel
theorem cuCA_6 : vectorT (get true) 6 [.C,.A] = rd uCA_6 := extend .C expRC cuA_6 _ huCA_6
theorem huCB_6 : ok (step rRC uB_6) uCB_6 = true := by decide +kernel
theorem cuCB_6 : vectorT (get true) 6 [.C,.B] = rd uCB_6 := extend .C expRC cuB_6 _ huCB_6
theorem huAAA_6 : ok (step rRA uAA_6) uAAA_6 = true := by decide +kernel
theorem cuAAA_6 : vectorT (get true) 6 [.A,.A,.A] = rd uAAA_6 := extend .A expRA cuAA_6 _ huAAA_6
theorem huAAB_6 : ok (step rRA uAB_6) uAAB_6 = true := by decide +kernel
theorem cuAAB_6 : vectorT (get true) 6 [.A,.A,.B] = rd uAAB_6 := extend .A expRA cuAB_6 _ huAAB_6
theorem huAAC_6 : ok (step rRA uAC_6) uAAC_6 = true := by decide +kernel
theorem cuAAC_6 : vectorT (get true) 6 [.A,.A,.C] = rd uAAC_6 := extend .A expRA cuAC_6 _ huAAC_6
theorem huABA_6 : ok (step rRA uBA_6) uABA_6 = true := by decide +kernel
theorem cuABA_6 : vectorT (get true) 6 [.A,.B,.A] = rd uABA_6 := extend .A expRA cuBA_6 _ huABA_6
theorem huABB_6 : ok (step rRA uBB_6) uABB_6 = true := by decide +kernel
theorem cuABB_6 : vectorT (get true) 6 [.A,.B,.B] = rd uABB_6 := extend .A expRA cuBB_6 _ huABB_6
theorem huABC_6 : ok (step rRA uBC_6) uABC_6 = true := by decide +kernel
theorem cuABC_6 : vectorT (get true) 6 [.A,.B,.C] = rd uABC_6 := extend .A expRA cuBC_6 _ huABC_6
theorem huACA_6 : ok (step rRA uCA_6) uACA_6 = true := by decide +kernel
theorem cuACA_6 : vectorT (get true) 6 [.A,.C,.A] = rd uACA_6 := extend .A expRA cuCA_6 _ huACA_6
theorem huACB_6 : ok (step rRA uCB_6) uACB_6 = true := by decide +kernel
theorem cuACB_6 : vectorT (get true) 6 [.A,.C,.B] = rd uACB_6 := extend .A expRA cuCB_6 _ huACB_6
theorem huBAA_6 : ok (step rRB uAA_6) uBAA_6 = true := by decide +kernel
theorem cuBAA_6 : vectorT (get true) 6 [.B,.A,.A] = rd uBAA_6 := extend .B expRB cuAA_6 _ huBAA_6
theorem huBAB_6 : ok (step rRB uAB_6) uBAB_6 = true := by decide +kernel
theorem cuBAB_6 : vectorT (get true) 6 [.B,.A,.B] = rd uBAB_6 := extend .B expRB cuAB_6 _ huBAB_6
theorem huBAC_6 : ok (step rRB uAC_6) uBAC_6 = true := by decide +kernel
theorem cuBAC_6 : vectorT (get true) 6 [.B,.A,.C] = rd uBAC_6 := extend .B expRB cuAC_6 _ huBAC_6
theorem huBBA_6 : ok (step rRB uBA_6) uBBA_6 = true := by decide +kernel
theorem cuBBA_6 : vectorT (get true) 6 [.B,.B,.A] = rd uBBA_6 := extend .B expRB cuBA_6 _ huBBA_6
theorem huBBB_6 : ok (step rRB uBB_6) uBBB_6 = true := by decide +kernel
theorem cuBBB_6 : vectorT (get true) 6 [.B,.B,.B] = rd uBBB_6 := extend .B expRB cuBB_6 _ huBBB_6
theorem huBBC_6 : ok (step rRB uBC_6) uBBC_6 = true := by decide +kernel
theorem cuBBC_6 : vectorT (get true) 6 [.B,.B,.C] = rd uBBC_6 := extend .B expRB cuBC_6 _ huBBC_6
theorem huBCA_6 : ok (step rRB uCA_6) uBCA_6 = true := by decide +kernel
theorem cuBCA_6 : vectorT (get true) 6 [.B,.C,.A] = rd uBCA_6 := extend .B expRB cuCA_6 _ huBCA_6
theorem huBCB_6 : ok (step rRB uCB_6) uBCB_6 = true := by decide +kernel
theorem cuBCB_6 : vectorT (get true) 6 [.B,.C,.B] = rd uBCB_6 := extend .B expRB cuCB_6 _ huBCB_6
theorem huCAA_6 : ok (step rRC uAA_6) uCAA_6 = true := by decide +kernel
theorem cuCAA_6 : vectorT (get true) 6 [.C,.A,.A] = rd uCAA_6 := extend .C expRC cuAA_6 _ huCAA_6
theorem huCAB_6 : ok (step rRC uAB_6) uCAB_6 = true := by decide +kernel
theorem cuCAB_6 : vectorT (get true) 6 [.C,.A,.B] = rd uCAB_6 := extend .C expRC cuAB_6 _ huCAB_6
theorem huCBA_6 : ok (step rRC uBA_6) uCBA_6 = true := by decide +kernel
theorem cuCBA_6 : vectorT (get true) 6 [.C,.B,.A] = rd uCBA_6 := extend .C expRC cuBA_6 _ huCBA_6
theorem huCBB_6 : ok (step rRC uBB_6) uCBB_6 = true := by decide +kernel
theorem cuCBB_6 : vectorT (get true) 6 [.C,.B,.B] = rd uCBB_6 := extend .C expRC cuBB_6 _ huCBB_6
theorem huAAAA_6 : ok (step rRA uAAA_6) uAAAA_6 = true := by decide +kernel
theorem cuAAAA_6 : vectorT (get true) 6 [.A,.A,.A,.A] = rd uAAAA_6 := extend .A expRA cuAAA_6 _ huAAAA_6
theorem huAAAB_6 : ok (step rRA uAAB_6) uAAAB_6 = true := by decide +kernel
theorem cuAAAB_6 : vectorT (get true) 6 [.A,.A,.A,.B] = rd uAAAB_6 := extend .A expRA cuAAB_6 _ huAAAB_6
theorem huAAAC_6 : ok (step rRA uAAC_6) uAAAC_6 = true := by decide +kernel
theorem cuAAAC_6 : vectorT (get true) 6 [.A,.A,.A,.C] = rd uAAAC_6 := extend .A expRA cuAAC_6 _ huAAAC_6
theorem huAABA_6 : ok (step rRA uABA_6) uAABA_6 = true := by decide +kernel
theorem cuAABA_6 : vectorT (get true) 6 [.A,.A,.B,.A] = rd uAABA_6 := extend .A expRA cuABA_6 _ huAABA_6
theorem huAABB_6 : ok (step rRA uABB_6) uAABB_6 = true := by decide +kernel
theorem cuAABB_6 : vectorT (get true) 6 [.A,.A,.B,.B] = rd uAABB_6 := extend .A expRA cuABB_6 _ huAABB_6
theorem huAABC_6 : ok (step rRA uABC_6) uAABC_6 = true := by decide +kernel
theorem cuAABC_6 : vectorT (get true) 6 [.A,.A,.B,.C] = rd uAABC_6 := extend .A expRA cuABC_6 _ huAABC_6
theorem huAACA_6 : ok (step rRA uACA_6) uAACA_6 = true := by decide +kernel
theorem cuAACA_6 : vectorT (get true) 6 [.A,.A,.C,.A] = rd uAACA_6 := extend .A expRA cuACA_6 _ huAACA_6
theorem huAACB_6 : ok (step rRA uACB_6) uAACB_6 = true := by decide +kernel
theorem cuAACB_6 : vectorT (get true) 6 [.A,.A,.C,.B] = rd uAACB_6 := extend .A expRA cuACB_6 _ huAACB_6
theorem huABAA_6 : ok (step rRA uBAA_6) uABAA_6 = true := by decide +kernel
theorem cuABAA_6 : vectorT (get true) 6 [.A,.B,.A,.A] = rd uABAA_6 := extend .A expRA cuBAA_6 _ huABAA_6
theorem huABAB_6 : ok (step rRA uBAB_6) uABAB_6 = true := by decide +kernel
theorem cuABAB_6 : vectorT (get true) 6 [.A,.B,.A,.B] = rd uABAB_6 := extend .A expRA cuBAB_6 _ huABAB_6
theorem huABAC_6 : ok (step rRA uBAC_6) uABAC_6 = true := by decide +kernel
theorem cuABAC_6 : vectorT (get true) 6 [.A,.B,.A,.C] = rd uABAC_6 := extend .A expRA cuBAC_6 _ huABAC_6
theorem huABBA_6 : ok (step rRA uBBA_6) uABBA_6 = true := by decide +kernel
theorem cuABBA_6 : vectorT (get true) 6 [.A,.B,.B,.A] = rd uABBA_6 := extend .A expRA cuBBA_6 _ huABBA_6
theorem huABBB_6 : ok (step rRA uBBB_6) uABBB_6 = true := by decide +kernel
theorem cuABBB_6 : vectorT (get true) 6 [.A,.B,.B,.B] = rd uABBB_6 := extend .A expRA cuBBB_6 _ huABBB_6
theorem huABBC_6 : ok (step rRA uBBC_6) uABBC_6 = true := by decide +kernel
theorem cuABBC_6 : vectorT (get true) 6 [.A,.B,.B,.C] = rd uABBC_6 := extend .A expRA cuBBC_6 _ huABBC_6
theorem huABCA_6 : ok (step rRA uBCA_6) uABCA_6 = true := by decide +kernel
theorem cuABCA_6 : vectorT (get true) 6 [.A,.B,.C,.A] = rd uABCA_6 := extend .A expRA cuBCA_6 _ huABCA_6
theorem huABCB_6 : ok (step rRA uBCB_6) uABCB_6 = true := by decide +kernel
theorem cuABCB_6 : vectorT (get true) 6 [.A,.B,.C,.B] = rd uABCB_6 := extend .A expRA cuBCB_6 _ huABCB_6
theorem huACAA_6 : ok (step rRA uCAA_6) uACAA_6 = true := by decide +kernel
theorem cuACAA_6 : vectorT (get true) 6 [.A,.C,.A,.A] = rd uACAA_6 := extend .A expRA cuCAA_6 _ huACAA_6
theorem huACAB_6 : ok (step rRA uCAB_6) uACAB_6 = true := by decide +kernel
theorem cuACAB_6 : vectorT (get true) 6 [.A,.C,.A,.B] = rd uACAB_6 := extend .A expRA cuCAB_6 _ huACAB_6
theorem huACBA_6 : ok (step rRA uCBA_6) uACBA_6 = true := by decide +kernel
theorem cuACBA_6 : vectorT (get true) 6 [.A,.C,.B,.A] = rd uACBA_6 := extend .A expRA cuCBA_6 _ huACBA_6
theorem huACBB_6 : ok (step rRA uCBB_6) uACBB_6 = true := by decide +kernel
theorem cuACBB_6 : vectorT (get true) 6 [.A,.C,.B,.B] = rd uACBB_6 := extend .A expRA cuCBB_6 _ huACBB_6
theorem huBAAA_6 : ok (step rRB uAAA_6) uBAAA_6 = true := by decide +kernel
theorem cuBAAA_6 : vectorT (get true) 6 [.B,.A,.A,.A] = rd uBAAA_6 := extend .B expRB cuAAA_6 _ huBAAA_6
theorem huBAAB_6 : ok (step rRB uAAB_6) uBAAB_6 = true := by decide +kernel
theorem cuBAAB_6 : vectorT (get true) 6 [.B,.A,.A,.B] = rd uBAAB_6 := extend .B expRB cuAAB_6 _ huBAAB_6
theorem huBAAC_6 : ok (step rRB uAAC_6) uBAAC_6 = true := by decide +kernel
theorem cuBAAC_6 : vectorT (get true) 6 [.B,.A,.A,.C] = rd uBAAC_6 := extend .B expRB cuAAC_6 _ huBAAC_6
theorem huBABA_6 : ok (step rRB uABA_6) uBABA_6 = true := by decide +kernel
theorem cuBABA_6 : vectorT (get true) 6 [.B,.A,.B,.A] = rd uBABA_6 := extend .B expRB cuABA_6 _ huBABA_6
theorem huBABB_6 : ok (step rRB uABB_6) uBABB_6 = true := by decide +kernel
theorem cuBABB_6 : vectorT (get true) 6 [.B,.A,.B,.B] = rd uBABB_6 := extend .B expRB cuABB_6 _ huBABB_6
theorem huBABC_6 : ok (step rRB uABC_6) uBABC_6 = true := by decide +kernel
theorem cuBABC_6 : vectorT (get true) 6 [.B,.A,.B,.C] = rd uBABC_6 := extend .B expRB cuABC_6 _ huBABC_6
theorem huBACA_6 : ok (step rRB uACA_6) uBACA_6 = true := by decide +kernel
theorem cuBACA_6 : vectorT (get true) 6 [.B,.A,.C,.A] = rd uBACA_6 := extend .B expRB cuACA_6 _ huBACA_6
theorem huBACB_6 : ok (step rRB uACB_6) uBACB_6 = true := by decide +kernel
theorem cuBACB_6 : vectorT (get true) 6 [.B,.A,.C,.B] = rd uBACB_6 := extend .B expRB cuACB_6 _ huBACB_6
theorem huBBAA_6 : ok (step rRB uBAA_6) uBBAA_6 = true := by decide +kernel
theorem cuBBAA_6 : vectorT (get true) 6 [.B,.B,.A,.A] = rd uBBAA_6 := extend .B expRB cuBAA_6 _ huBBAA_6
theorem huBBAB_6 : ok (step rRB uBAB_6) uBBAB_6 = true := by decide +kernel
theorem cuBBAB_6 : vectorT (get true) 6 [.B,.B,.A,.B] = rd uBBAB_6 := extend .B expRB cuBAB_6 _ huBBAB_6
theorem huBBAC_6 : ok (step rRB uBAC_6) uBBAC_6 = true := by decide +kernel
theorem cuBBAC_6 : vectorT (get true) 6 [.B,.B,.A,.C] = rd uBBAC_6 := extend .B expRB cuBAC_6 _ huBBAC_6
theorem huBBBA_6 : ok (step rRB uBBA_6) uBBBA_6 = true := by decide +kernel
theorem cuBBBA_6 : vectorT (get true) 6 [.B,.B,.B,.A] = rd uBBBA_6 := extend .B expRB cuBBA_6 _ huBBBA_6
theorem huBBBB_6 : ok (step rRB uBBB_6) uBBBB_6 = true := by decide +kernel
theorem cuBBBB_6 : vectorT (get true) 6 [.B,.B,.B,.B] = rd uBBBB_6 := extend .B expRB cuBBB_6 _ huBBBB_6
theorem huBBBC_6 : ok (step rRB uBBC_6) uBBBC_6 = true := by decide +kernel
theorem cuBBBC_6 : vectorT (get true) 6 [.B,.B,.B,.C] = rd uBBBC_6 := extend .B expRB cuBBC_6 _ huBBBC_6
theorem huBBCA_6 : ok (step rRB uBCA_6) uBBCA_6 = true := by decide +kernel
theorem cuBBCA_6 : vectorT (get true) 6 [.B,.B,.C,.A] = rd uBBCA_6 := extend .B expRB cuBCA_6 _ huBBCA_6
theorem huBBCB_6 : ok (step rRB uBCB_6) uBBCB_6 = true := by decide +kernel
theorem cuBBCB_6 : vectorT (get true) 6 [.B,.B,.C,.B] = rd uBBCB_6 := extend .B expRB cuBCB_6 _ huBBCB_6
theorem huBCAA_6 : ok (step rRB uCAA_6) uBCAA_6 = true := by decide +kernel
theorem cuBCAA_6 : vectorT (get true) 6 [.B,.C,.A,.A] = rd uBCAA_6 := extend .B expRB cuCAA_6 _ huBCAA_6
theorem huBCAB_6 : ok (step rRB uCAB_6) uBCAB_6 = true := by decide +kernel
theorem cuBCAB_6 : vectorT (get true) 6 [.B,.C,.A,.B] = rd uBCAB_6 := extend .B expRB cuCAB_6 _ huBCAB_6
theorem huBCBA_6 : ok (step rRB uCBA_6) uBCBA_6 = true := by decide +kernel
theorem cuBCBA_6 : vectorT (get true) 6 [.B,.C,.B,.A] = rd uBCBA_6 := extend .B expRB cuCBA_6 _ huBCBA_6
theorem huBCBB_6 : ok (step rRB uCBB_6) uBCBB_6 = true := by decide +kernel
theorem cuBCBB_6 : vectorT (get true) 6 [.B,.C,.B,.B] = rd uBCBB_6 := extend .B expRB cuCBB_6 _ huBCBB_6
theorem huCAAA_6 : ok (step rRC uAAA_6) uCAAA_6 = true := by decide +kernel
theorem cuCAAA_6 : vectorT (get true) 6 [.C,.A,.A,.A] = rd uCAAA_6 := extend .C expRC cuAAA_6 _ huCAAA_6
theorem huCAAB_6 : ok (step rRC uAAB_6) uCAAB_6 = true := by decide +kernel
theorem cuCAAB_6 : vectorT (get true) 6 [.C,.A,.A,.B] = rd uCAAB_6 := extend .C expRC cuAAB_6 _ huCAAB_6
theorem huCABA_6 : ok (step rRC uABA_6) uCABA_6 = true := by decide +kernel
theorem cuCABA_6 : vectorT (get true) 6 [.C,.A,.B,.A] = rd uCABA_6 := extend .C expRC cuABA_6 _ huCABA_6
theorem huCABB_6 : ok (step rRC uABB_6) uCABB_6 = true := by decide +kernel
theorem cuCABB_6 : vectorT (get true) 6 [.C,.A,.B,.B] = rd uCABB_6 := extend .C expRC cuABB_6 _ huCABB_6
theorem huCBAA_6 : ok (step rRC uBAA_6) uCBAA_6 = true := by decide +kernel
theorem cuCBAA_6 : vectorT (get true) 6 [.C,.B,.A,.A] = rd uCBAA_6 := extend .C expRC cuBAA_6 _ huCBAA_6
theorem huCBAB_6 : ok (step rRC uBAB_6) uCBAB_6 = true := by decide +kernel
theorem cuCBAB_6 : vectorT (get true) 6 [.C,.B,.A,.B] = rd uCBAB_6 := extend .C expRC cuBAB_6 _ huCBAB_6
theorem huCBBA_6 : ok (step rRC uBBA_6) uCBBA_6 = true := by decide +kernel
theorem cuCBBA_6 : vectorT (get true) 6 [.C,.B,.B,.A] = rd uCBBA_6 := extend .C expRC cuBBA_6 _ huCBBA_6
theorem huCBBB_6 : ok (step rRC uBBB_6) uCBBB_6 = true := by decide +kernel
theorem cuCBBB_6 : vectorT (get true) 6 [.C,.B,.B,.B] = rd uCBBB_6 := extend .C expRC cuBBB_6 _ huCBBB_6
end Kinetic.Uniform.Grid.Fast.VI
