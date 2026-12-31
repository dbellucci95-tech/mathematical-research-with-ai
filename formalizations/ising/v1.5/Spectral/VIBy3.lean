import VIProofRA
import VIProofRB
import VIProofRC
import VIEntries
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem cu_3 : vectorT (get true) 3 [] = rd u_3 := empty true 3
theorem huA_3 : ok (step rRA u_3) uA_3 = true := by decide +kernel
theorem cuA_3 : vectorT (get true) 3 [.A] = rd uA_3 := extend .A expRA cu_3 _ huA_3
theorem huB_3 : ok (step rRB u_3) uB_3 = true := by decide +kernel
theorem cuB_3 : vectorT (get true) 3 [.B] = rd uB_3 := extend .B expRB cu_3 _ huB_3
theorem huC_3 : ok (step rRC u_3) uC_3 = true := by decide +kernel
theorem cuC_3 : vectorT (get true) 3 [.C] = rd uC_3 := extend .C expRC cu_3 _ huC_3
theorem huAA_3 : ok (step rRA uA_3) uAA_3 = true := by decide +kernel
theorem cuAA_3 : vectorT (get true) 3 [.A,.A] = rd uAA_3 := extend .A expRA cuA_3 _ huAA_3
theorem huAB_3 : ok (step rRA uB_3) uAB_3 = true := by decide +kernel
theorem cuAB_3 : vectorT (get true) 3 [.A,.B] = rd uAB_3 := extend .A expRA cuB_3 _ huAB_3
theorem huAC_3 : ok (step rRA uC_3) uAC_3 = true := by decide +kernel
theorem cuAC_3 : vectorT (get true) 3 [.A,.C] = rd uAC_3 := extend .A expRA cuC_3 _ huAC_3
theorem huBA_3 : ok (step rRB uA_3) uBA_3 = true := by decide +kernel
theorem cuBA_3 : vectorT (get true) 3 [.B,.A] = rd uBA_3 := extend .B expRB cuA_3 _ huBA_3
theorem huBB_3 : ok (step rRB uB_3) uBB_3 = true := by decide +kernel
theorem cuBB_3 : vectorT (get true) 3 [.B,.B] = rd uBB_3 := extend .B expRB cuB_3 _ huBB_3
theorem huBC_3 : ok (step rRB uC_3) uBC_3 = true := by decide +kernel
theorem cuBC_3 : vectorT (get true) 3 [.B,.C] = rd uBC_3 := extend .B expRB cuC_3 _ huBC_3
theorem huCA_3 : ok (step rRC uA_3) uCA_3 = true := by decide +kernel
theorem cuCA_3 : vectorT (get true) 3 [.C,.A] = rd uCA_3 := extend .C expRC cuA_3 _ huCA_3
theorem huCB_3 : ok (step rRC uB_3) uCB_3 = true := by decide +kernel
theorem cuCB_3 : vectorT (get true) 3 [.C,.B] = rd uCB_3 := extend .C expRC cuB_3 _ huCB_3
theorem huAAA_3 : ok (step rRA uAA_3) uAAA_3 = true := by decide +kernel
theorem cuAAA_3 : vectorT (get true) 3 [.A,.A,.A] = rd uAAA_3 := extend .A expRA cuAA_3 _ huAAA_3
theorem huAAB_3 : ok (step rRA uAB_3) uAAB_3 = true := by decide +kernel
theorem cuAAB_3 : vectorT (get true) 3 [.A,.A,.B] = rd uAAB_3 := extend .A expRA cuAB_3 _ huAAB_3
theorem huAAC_3 : ok (step rRA uAC_3) uAAC_3 = true := by decide +kernel
theorem cuAAC_3 : vectorT (get true) 3 [.A,.A,.C] = rd uAAC_3 := extend .A expRA cuAC_3 _ huAAC_3
theorem huABA_3 : ok (step rRA uBA_3) uABA_3 = true := by decide +kernel
theorem cuABA_3 : vectorT (get true) 3 [.A,.B,.A] = rd uABA_3 := extend .A expRA cuBA_3 _ huABA_3
theorem huABB_3 : ok (step rRA uBB_3) uABB_3 = true := by decide +kernel
theorem cuABB_3 : vectorT (get true) 3 [.A,.B,.B] = rd uABB_3 := extend .A expRA cuBB_3 _ huABB_3
theorem huABC_3 : ok (step rRA uBC_3) uABC_3 = true := by decide +kernel
theorem cuABC_3 : vectorT (get true) 3 [.A,.B,.C] = rd uABC_3 := extend .A expRA cuBC_3 _ huABC_3
theorem huACA_3 : ok (step rRA uCA_3) uACA_3 = true := by decide +kernel
theorem cuACA_3 : vectorT (get true) 3 [.A,.C,.A] = rd uACA_3 := extend .A expRA cuCA_3 _ huACA_3
theorem huACB_3 : ok (step rRA uCB_3) uACB_3 = true := by decide +kernel
theorem cuACB_3 : vectorT (get true) 3 [.A,.C,.B] = rd uACB_3 := extend .A expRA cuCB_3 _ huACB_3
theorem huBAA_3 : ok (step rRB uAA_3) uBAA_3 = true := by decide +kernel
theorem cuBAA_3 : vectorT (get true) 3 [.B,.A,.A] = rd uBAA_3 := extend .B expRB cuAA_3 _ huBAA_3
theorem huBAB_3 : ok (step rRB uAB_3) uBAB_3 = true := by decide +kernel
theorem cuBAB_3 : vectorT (get true) 3 [.B,.A,.B] = rd uBAB_3 := extend .B expRB cuAB_3 _ huBAB_3
theorem huBAC_3 : ok (step rRB uAC_3) uBAC_3 = true := by decide +kernel
theorem cuBAC_3 : vectorT (get true) 3 [.B,.A,.C] = rd uBAC_3 := extend .B expRB cuAC_3 _ huBAC_3
theorem huBBA_3 : ok (step rRB uBA_3) uBBA_3 = true := by decide +kernel
theorem cuBBA_3 : vectorT (get true) 3 [.B,.B,.A] = rd uBBA_3 := extend .B expRB cuBA_3 _ huBBA_3
theorem huBBB_3 : ok (step rRB uBB_3) uBBB_3 = true := by decide +kernel
theorem cuBBB_3 : vectorT (get true) 3 [.B,.B,.B] = rd uBBB_3 := extend .B expRB cuBB_3 _ huBBB_3
theorem huBBC_3 : ok (step rRB uBC_3) uBBC_3 = true := by decide +kernel
theorem cuBBC_3 : vectorT (get true) 3 [.B,.B,.C] = rd uBBC_3 := extend .B expRB cuBC_3 _ huBBC_3
theorem huBCA_3 : ok (step rRB uCA_3) uBCA_3 = true := by decide +kernel
theorem cuBCA_3 : vectorT (get true) 3 [.B,.C,.A] = rd uBCA_3 := extend .B expRB cuCA_3 _ huBCA_3
theorem huBCB_3 : ok (step rRB uCB_3) uBCB_3 = true := by decide +kernel
theorem cuBCB_3 : vectorT (get true) 3 [.B,.C,.B] = rd uBCB_3 := extend .B expRB cuCB_3 _ huBCB_3
theorem huCAA_3 : ok (step rRC uAA_3) uCAA_3 = true := by decide +kernel
theorem cuCAA_3 : vectorT (get true) 3 [.C,.A,.A] = rd uCAA_3 := extend .C expRC cuAA_3 _ huCAA_3
theorem huCAB_3 : ok (step rRC uAB_3) uCAB_3 = true := by decide +kernel
theorem cuCAB_3 : vectorT (get true) 3 [.C,.A,.B] = rd uCAB_3 := extend .C expRC cuAB_3 _ huCAB_3
theorem huCBA_3 : ok (step rRC uBA_3) uCBA_3 = true := by decide +kernel
theorem cuCBA_3 : vectorT (get true) 3 [.C,.B,.A] = rd uCBA_3 := extend .C expRC cuBA_3 _ huCBA_3
theorem huCBB_3 : ok (step rRC uBB_3) uCBB_3 = true := by decide +kernel
theorem cuCBB_3 : vectorT (get true) 3 [.C,.B,.B] = rd uCBB_3 := extend .C expRC cuBB_3 _ huCBB_3
theorem huAAAA_3 : ok (step rRA uAAA_3) uAAAA_3 = true := by decide +kernel
theorem cuAAAA_3 : vectorT (get true) 3 [.A,.A,.A,.A] = rd uAAAA_3 := extend .A expRA cuAAA_3 _ huAAAA_3
theorem huAAAB_3 : ok (step rRA uAAB_3) uAAAB_3 = true := by decide +kernel
theorem cuAAAB_3 : vectorT (get true) 3 [.A,.A,.A,.B] = rd uAAAB_3 := extend .A expRA cuAAB_3 _ huAAAB_3
theorem huAAAC_3 : ok (step rRA uAAC_3) uAAAC_3 = true := by decide +kernel
theorem cuAAAC_3 : vectorT (get true) 3 [.A,.A,.A,.C] = rd uAAAC_3 := extend .A expRA cuAAC_3 _ huAAAC_3
theorem huAABA_3 : ok (step rRA uABA_3) uAABA_3 = true := by decide +kernel
theorem cuAABA_3 : vectorT (get true) 3 [.A,.A,.B,.A] = rd uAABA_3 := extend .A expRA cuABA_3 _ huAABA_3
theorem huAABB_3 : ok (step rRA uABB_3) uAABB_3 = true := by decide +kernel
theorem cuAABB_3 : vectorT (get true) 3 [.A,.A,.B,.B] = rd uAABB_3 := extend .A expRA cuABB_3 _ huAABB_3
theorem huAABC_3 : ok (step rRA uABC_3) uAABC_3 = true := by decide +kernel
theorem cuAABC_3 : vectorT (get true) 3 [.A,.A,.B,.C] = rd uAABC_3 := extend .A expRA cuABC_3 _ huAABC_3
theorem huAACA_3 : ok (step rRA uACA_3) uAACA_3 = true := by decide +kernel
theorem cuAACA_3 : vectorT (get true) 3 [.A,.A,.C,.A] = rd uAACA_3 := extend .A expRA cuACA_3 _ huAACA_3
theorem huAACB_3 : ok (step rRA uACB_3) uAACB_3 = true := by decide +kernel
theorem cuAACB_3 : vectorT (get true) 3 [.A,.A,.C,.B] = rd uAACB_3 := extend .A expRA cuACB_3 _ huAACB_3
theorem huABAA_3 : ok (step rRA uBAA_3) uABAA_3 = true := by decide +kernel
theorem cuABAA_3 : vectorT (get true) 3 [.A,.B,.A,.A] = rd uABAA_3 := extend .A expRA cuBAA_3 _ huABAA_3
theorem huABAB_3 : ok (step rRA uBAB_3) uABAB_3 = true := by decide +kernel
theorem cuABAB_3 : vectorT (get true) 3 [.A,.B,.A,.B] = rd uABAB_3 := extend .A expRA cuBAB_3 _ huABAB_3
theorem huABAC_3 : ok (step rRA uBAC_3) uABAC_3 = true := by decide +kernel
theorem cuABAC_3 : vectorT (get true) 3 [.A,.B,.A,.C] = rd uABAC_3 := extend .A expRA cuBAC_3 _ huABAC_3
theorem huABBA_3 : ok (step rRA uBBA_3) uABBA_3 = true := by decide +kernel
theorem cuABBA_3 : vectorT (get true) 3 [.A,.B,.B,.A] = rd uABBA_3 := extend .A expRA cuBBA_3 _ huABBA_3
theorem huABBB_3 : ok (step rRA uBBB_3) uABBB_3 = true := by decide +kernel
theorem cuABBB_3 : vectorT (get true) 3 [.A,.B,.B,.B] = rd uABBB_3 := extend .A expRA cuBBB_3 _ huABBB_3
theorem huABBC_3 : ok (step rRA uBBC_3) uABBC_3 = true := by decide +kernel
theorem cuABBC_3 : vectorT (get true) 3 [.A,.B,.B,.C] = rd uABBC_3 := extend .A expRA cuBBC_3 _ huABBC_3
theorem huABCA_3 : ok (step rRA uBCA_3) uABCA_3 = true := by decide +kernel
theorem cuABCA_3 : vectorT (get true) 3 [.A,.B,.C,.A] = rd uABCA_3 := extend .A expRA cuBCA_3 _ huABCA_3
theorem huABCB_3 : ok (step rRA uBCB_3) uABCB_3 = true := by decide +kernel
theorem cuABCB_3 : vectorT (get true) 3 [.A,.B,.C,.B] = rd uABCB_3 := extend .A expRA cuBCB_3 _ huABCB_3
theorem huACAA_3 : ok (step rRA uCAA_3) uACAA_3 = true := by decide +kernel
theorem cuACAA_3 : vectorT (get true) 3 [.A,.C,.A,.A] = rd uACAA_3 := extend .A expRA cuCAA_3 _ huACAA_3
theorem huACAB_3 : ok (step rRA uCAB_3) uACAB_3 = true := by decide +kernel
theorem cuACAB_3 : vectorT (get true) 3 [.A,.C,.A,.B] = rd uACAB_3 := extend .A expRA cuCAB_3 _ huACAB_3
theorem huACBA_3 : ok (step rRA uCBA_3) uACBA_3 = true := by decide +kernel
theorem cuACBA_3 : vectorT (get true) 3 [.A,.C,.B,.A] = rd uACBA_3 := extend .A expRA cuCBA_3 _ huACBA_3
theorem huACBB_3 : ok (step rRA uCBB_3) uACBB_3 = true := by decide +kernel
theorem cuACBB_3 : vectorT (get true) 3 [.A,.C,.B,.B] = rd uACBB_3 := extend .A expRA cuCBB_3 _ huACBB_3
theorem huBAAA_3 : ok (step rRB uAAA_3) uBAAA_3 = true := by decide +kernel
theorem cuBAAA_3 : vectorT (get true) 3 [.B,.A,.A,.A] = rd uBAAA_3 := extend .B expRB cuAAA_3 _ huBAAA_3
theorem huBAAB_3 : ok (step rRB uAAB_3) uBAAB_3 = true := by decide +kernel
theorem cuBAAB_3 : vectorT (get true) 3 [.B,.A,.A,.B] = rd uBAAB_3 := extend .B expRB cuAAB_3 _ huBAAB_3
theorem huBAAC_3 : ok (step rRB uAAC_3) uBAAC_3 = true := by decide +kernel
theorem cuBAAC_3 : vectorT (get true) 3 [.B,.A,.A,.C] = rd uBAAC_3 := extend .B expRB cuAAC_3 _ huBAAC_3
theorem huBABA_3 : ok (step rRB uABA_3) uBABA_3 = true := by decide +kernel
theorem cuBABA_3 : vectorT (get true) 3 [.B,.A,.B,.A] = rd uBABA_3 := extend .B expRB cuABA_3 _ huBABA_3
theorem huBABB_3 : ok (step rRB uABB_3) uBABB_3 = true := by decide +kernel
theorem cuBABB_3 : vectorT (get true) 3 [.B,.A,.B,.B] = rd uBABB_3 := extend .B expRB cuABB_3 _ huBABB_3
theorem huBABC_3 : ok (step rRB uABC_3) uBABC_3 = true := by decide +kernel
theorem cuBABC_3 : vectorT (get true) 3 [.B,.A,.B,.C] = rd uBABC_3 := extend .B expRB cuABC_3 _ huBABC_3
theorem huBACA_3 : ok (step rRB uACA_3) uBACA_3 = true := by decide +kernel
theorem cuBACA_3 : vectorT (get true) 3 [.B,.A,.C,.A] = rd uBACA_3 := extend .B expRB cuACA_3 _ huBACA_3
theorem huBACB_3 : ok (step rRB uACB_3) uBACB_3 = true := by decide +kernel
theorem cuBACB_3 : vectorT (get true) 3 [.B,.A,.C,.B] = rd uBACB_3 := extend .B expRB cuACB_3 _ huBACB_3
theorem huBBAA_3 : ok (step rRB uBAA_3) uBBAA_3 = true := by decide +kernel
theorem cuBBAA_3 : vectorT (get true) 3 [.B,.B,.A,.A] = rd uBBAA_3 := extend .B expRB cuBAA_3 _ huBBAA_3
theorem huBBAB_3 : ok (step rRB uBAB_3) uBBAB_3 = true := by decide +kernel
theorem cuBBAB_3 : vectorT (get true) 3 [.B,.B,.A,.B] = rd uBBAB_3 := extend .B expRB cuBAB_3 _ huBBAB_3
theorem huBBAC_3 : ok (step rRB uBAC_3) uBBAC_3 = true := by decide +kernel
theorem cuBBAC_3 : vectorT (get true) 3 [.B,.B,.A,.C] = rd uBBAC_3 := extend .B expRB cuBAC_3 _ huBBAC_3
theorem huBBBA_3 : ok (step rRB uBBA_3) uBBBA_3 = true := by decide +kernel
theorem cuBBBA_3 : vectorT (get true) 3 [.B,.B,.B,.A] = rd uBBBA_3 := extend .B expRB cuBBA_3 _ huBBBA_3
theorem huBBBB_3 : ok (step rRB uBBB_3) uBBBB_3 = true := by decide +kernel
theorem cuBBBB_3 : vectorT (get true) 3 [.B,.B,.B,.B] = rd uBBBB_3 := extend .B expRB cuBBB_3 _ huBBBB_3
theorem huBBBC_3 : ok (step rRB uBBC_3) uBBBC_3 = true := by decide +kernel
theorem cuBBBC_3 : vectorT (get true) 3 [.B,.B,.B,.C] = rd uBBBC_3 := extend .B expRB cuBBC_3 _ huBBBC_3
theorem huBBCA_3 : ok (step rRB uBCA_3) uBBCA_3 = true := by decide +kernel
theorem cuBBCA_3 : vectorT (get true) 3 [.B,.B,.C,.A] = rd uBBCA_3 := extend .B expRB cuBCA_3 _ huBBCA_3
theorem huBBCB_3 : ok (step rRB uBCB_3) uBBCB_3 = true := by decide +kernel
theorem cuBBCB_3 : vectorT (get true) 3 [.B,.B,.C,.B] = rd uBBCB_3 := extend .B expRB cuBCB_3 _ huBBCB_3
theorem huBCAA_3 : ok (step rRB uCAA_3) uBCAA_3 = true := by decide +kernel
theorem cuBCAA_3 : vectorT (get true) 3 [.B,.C,.A,.A] = rd uBCAA_3 := extend .B expRB cuCAA_3 _ huBCAA_3
theorem huBCAB_3 : ok (step rRB uCAB_3) uBCAB_3 = true := by decide +kernel
theorem cuBCAB_3 : vectorT (get true) 3 [.B,.C,.A,.B] = rd uBCAB_3 := extend .B expRB cuCAB_3 _ huBCAB_3
theorem huBCBA_3 : ok (step rRB uCBA_3) uBCBA_3 = true := by decide +kernel
theorem cuBCBA_3 : vectorT (get true) 3 [.B,.C,.B,.A] = rd uBCBA_3 := extend .B expRB cuCBA_3 _ huBCBA_3
theorem huBCBB_3 : ok (step rRB uCBB_3) uBCBB_3 = true := by decide +kernel
theorem cuBCBB_3 : vectorT (get true) 3 [.B,.C,.B,.B] = rd uBCBB_3 := extend .B expRB cuCBB_3 _ huBCBB_3
theorem huCAAA_3 : ok (step rRC uAAA_3) uCAAA_3 = true := by decide +kernel
theorem cuCAAA_3 : vectorT (get true) 3 [.C,.A,.A,.A] = rd uCAAA_3 := extend .C expRC cuAAA_3 _ huCAAA_3
theorem huCAAB_3 : ok (step rRC uAAB_3) uCAAB_3 = true := by decide +kernel
theorem cuCAAB_3 : vectorT (get true) 3 [.C,.A,.A,.B] = rd uCAAB_3 := extend .C expRC cuAAB_3 _ huCAAB_3
theorem huCABA_3 : ok (step rRC uABA_3) uCABA_3 = true := by decide +kernel
theorem cuCABA_3 : vectorT (get true) 3 [.C,.A,.B,.A] = rd uCABA_3 := extend .C expRC cuABA_3 _ huCABA_3
theorem huCABB_3 : ok (step rRC uABB_3) uCABB_3 = true := by decide +kernel
theorem cuCABB_3 : vectorT (get true) 3 [.C,.A,.B,.B] = rd uCABB_3 := extend .C expRC cuABB_3 _ huCABB_3
theorem huCBAA_3 : ok (step rRC uBAA_3) uCBAA_3 = true := by decide +kernel
theorem cuCBAA_3 : vectorT (get true) 3 [.C,.B,.A,.A] = rd uCBAA_3 := extend .C expRC cuBAA_3 _ huCBAA_3
theorem huCBAB_3 : ok (step rRC uBAB_3) uCBAB_3 = true := by decide +kernel
theorem cuCBAB_3 : vectorT (get true) 3 [.C,.B,.A,.B] = rd uCBAB_3 := extend .C expRC cuBAB_3 _ huCBAB_3
theorem huCBBA_3 : ok (step rRC uBBA_3) uCBBA_3 = true := by decide +kernel
theorem cuCBBA_3 : vectorT (get true) 3 [.C,.B,.B,.A] = rd uCBBA_3 := extend .C expRC cuBBA_3 _ huCBBA_3
theorem huCBBB_3 : ok (step rRC uBBB_3) uCBBB_3 = true := by decide +kernel
theorem cuCBBB_3 : vectorT (get true) 3 [.C,.B,.B,.B] = rd uCBBB_3 := extend .C expRC cuBBB_3 _ huCBBB_3
end Kinetic.Uniform.Grid.Fast.VI
