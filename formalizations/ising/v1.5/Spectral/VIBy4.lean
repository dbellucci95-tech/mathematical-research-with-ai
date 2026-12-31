import VIProofRA
import VIProofRB
import VIProofRC
import VIEntries
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem cu_4 : vectorT (get true) 4 [] = rd u_4 := empty true 4
theorem huA_4 : ok (step rRA u_4) uA_4 = true := by decide +kernel
theorem cuA_4 : vectorT (get true) 4 [.A] = rd uA_4 := extend .A expRA cu_4 _ huA_4
theorem huB_4 : ok (step rRB u_4) uB_4 = true := by decide +kernel
theorem cuB_4 : vectorT (get true) 4 [.B] = rd uB_4 := extend .B expRB cu_4 _ huB_4
theorem huC_4 : ok (step rRC u_4) uC_4 = true := by decide +kernel
theorem cuC_4 : vectorT (get true) 4 [.C] = rd uC_4 := extend .C expRC cu_4 _ huC_4
theorem huAA_4 : ok (step rRA uA_4) uAA_4 = true := by decide +kernel
theorem cuAA_4 : vectorT (get true) 4 [.A,.A] = rd uAA_4 := extend .A expRA cuA_4 _ huAA_4
theorem huAB_4 : ok (step rRA uB_4) uAB_4 = true := by decide +kernel
theorem cuAB_4 : vectorT (get true) 4 [.A,.B] = rd uAB_4 := extend .A expRA cuB_4 _ huAB_4
theorem huAC_4 : ok (step rRA uC_4) uAC_4 = true := by decide +kernel
theorem cuAC_4 : vectorT (get true) 4 [.A,.C] = rd uAC_4 := extend .A expRA cuC_4 _ huAC_4
theorem huBA_4 : ok (step rRB uA_4) uBA_4 = true := by decide +kernel
theorem cuBA_4 : vectorT (get true) 4 [.B,.A] = rd uBA_4 := extend .B expRB cuA_4 _ huBA_4
theorem huBB_4 : ok (step rRB uB_4) uBB_4 = true := by decide +kernel
theorem cuBB_4 : vectorT (get true) 4 [.B,.B] = rd uBB_4 := extend .B expRB cuB_4 _ huBB_4
theorem huBC_4 : ok (step rRB uC_4) uBC_4 = true := by decide +kernel
theorem cuBC_4 : vectorT (get true) 4 [.B,.C] = rd uBC_4 := extend .B expRB cuC_4 _ huBC_4
theorem huCA_4 : ok (step rRC uA_4) uCA_4 = true := by decide +kernel
theorem cuCA_4 : vectorT (get true) 4 [.C,.A] = rd uCA_4 := extend .C expRC cuA_4 _ huCA_4
theorem huCB_4 : ok (step rRC uB_4) uCB_4 = true := by decide +kernel
theorem cuCB_4 : vectorT (get true) 4 [.C,.B] = rd uCB_4 := extend .C expRC cuB_4 _ huCB_4
theorem huAAA_4 : ok (step rRA uAA_4) uAAA_4 = true := by decide +kernel
theorem cuAAA_4 : vectorT (get true) 4 [.A,.A,.A] = rd uAAA_4 := extend .A expRA cuAA_4 _ huAAA_4
theorem huAAB_4 : ok (step rRA uAB_4) uAAB_4 = true := by decide +kernel
theorem cuAAB_4 : vectorT (get true) 4 [.A,.A,.B] = rd uAAB_4 := extend .A expRA cuAB_4 _ huAAB_4
theorem huAAC_4 : ok (step rRA uAC_4) uAAC_4 = true := by decide +kernel
theorem cuAAC_4 : vectorT (get true) 4 [.A,.A,.C] = rd uAAC_4 := extend .A expRA cuAC_4 _ huAAC_4
theorem huABA_4 : ok (step rRA uBA_4) uABA_4 = true := by decide +kernel
theorem cuABA_4 : vectorT (get true) 4 [.A,.B,.A] = rd uABA_4 := extend .A expRA cuBA_4 _ huABA_4
theorem huABB_4 : ok (step rRA uBB_4) uABB_4 = true := by decide +kernel
theorem cuABB_4 : vectorT (get true) 4 [.A,.B,.B] = rd uABB_4 := extend .A expRA cuBB_4 _ huABB_4
theorem huABC_4 : ok (step rRA uBC_4) uABC_4 = true := by decide +kernel
theorem cuABC_4 : vectorT (get true) 4 [.A,.B,.C] = rd uABC_4 := extend .A expRA cuBC_4 _ huABC_4
theorem huACA_4 : ok (step rRA uCA_4) uACA_4 = true := by decide +kernel
theorem cuACA_4 : vectorT (get true) 4 [.A,.C,.A] = rd uACA_4 := extend .A expRA cuCA_4 _ huACA_4
theorem huACB_4 : ok (step rRA uCB_4) uACB_4 = true := by decide +kernel
theorem cuACB_4 : vectorT (get true) 4 [.A,.C,.B] = rd uACB_4 := extend .A expRA cuCB_4 _ huACB_4
theorem huBAA_4 : ok (step rRB uAA_4) uBAA_4 = true := by decide +kernel
theorem cuBAA_4 : vectorT (get true) 4 [.B,.A,.A] = rd uBAA_4 := extend .B expRB cuAA_4 _ huBAA_4
theorem huBAB_4 : ok (step rRB uAB_4) uBAB_4 = true := by decide +kernel
theorem cuBAB_4 : vectorT (get true) 4 [.B,.A,.B] = rd uBAB_4 := extend .B expRB cuAB_4 _ huBAB_4
theorem huBAC_4 : ok (step rRB uAC_4) uBAC_4 = true := by decide +kernel
theorem cuBAC_4 : vectorT (get true) 4 [.B,.A,.C] = rd uBAC_4 := extend .B expRB cuAC_4 _ huBAC_4
theorem huBBA_4 : ok (step rRB uBA_4) uBBA_4 = true := by decide +kernel
theorem cuBBA_4 : vectorT (get true) 4 [.B,.B,.A] = rd uBBA_4 := extend .B expRB cuBA_4 _ huBBA_4
theorem huBBB_4 : ok (step rRB uBB_4) uBBB_4 = true := by decide +kernel
theorem cuBBB_4 : vectorT (get true) 4 [.B,.B,.B] = rd uBBB_4 := extend .B expRB cuBB_4 _ huBBB_4
theorem huBBC_4 : ok (step rRB uBC_4) uBBC_4 = true := by decide +kernel
theorem cuBBC_4 : vectorT (get true) 4 [.B,.B,.C] = rd uBBC_4 := extend .B expRB cuBC_4 _ huBBC_4
theorem huBCA_4 : ok (step rRB uCA_4) uBCA_4 = true := by decide +kernel
theorem cuBCA_4 : vectorT (get true) 4 [.B,.C,.A] = rd uBCA_4 := extend .B expRB cuCA_4 _ huBCA_4
theorem huBCB_4 : ok (step rRB uCB_4) uBCB_4 = true := by decide +kernel
theorem cuBCB_4 : vectorT (get true) 4 [.B,.C,.B] = rd uBCB_4 := extend .B expRB cuCB_4 _ huBCB_4
theorem huCAA_4 : ok (step rRC uAA_4) uCAA_4 = true := by decide +kernel
theorem cuCAA_4 : vectorT (get true) 4 [.C,.A,.A] = rd uCAA_4 := extend .C expRC cuAA_4 _ huCAA_4
theorem huCAB_4 : ok (step rRC uAB_4) uCAB_4 = true := by decide +kernel
theorem cuCAB_4 : vectorT (get true) 4 [.C,.A,.B] = rd uCAB_4 := extend .C expRC cuAB_4 _ huCAB_4
theorem huCBA_4 : ok (step rRC uBA_4) uCBA_4 = true := by decide +kernel
theorem cuCBA_4 : vectorT (get true) 4 [.C,.B,.A] = rd uCBA_4 := extend .C expRC cuBA_4 _ huCBA_4
theorem huCBB_4 : ok (step rRC uBB_4) uCBB_4 = true := by decide +kernel
theorem cuCBB_4 : vectorT (get true) 4 [.C,.B,.B] = rd uCBB_4 := extend .C expRC cuBB_4 _ huCBB_4
theorem huAAAA_4 : ok (step rRA uAAA_4) uAAAA_4 = true := by decide +kernel
theorem cuAAAA_4 : vectorT (get true) 4 [.A,.A,.A,.A] = rd uAAAA_4 := extend .A expRA cuAAA_4 _ huAAAA_4
theorem huAAAB_4 : ok (step rRA uAAB_4) uAAAB_4 = true := by decide +kernel
theorem cuAAAB_4 : vectorT (get true) 4 [.A,.A,.A,.B] = rd uAAAB_4 := extend .A expRA cuAAB_4 _ huAAAB_4
theorem huAAAC_4 : ok (step rRA uAAC_4) uAAAC_4 = true := by decide +kernel
theorem cuAAAC_4 : vectorT (get true) 4 [.A,.A,.A,.C] = rd uAAAC_4 := extend .A expRA cuAAC_4 _ huAAAC_4
theorem huAABA_4 : ok (step rRA uABA_4) uAABA_4 = true := by decide +kernel
theorem cuAABA_4 : vectorT (get true) 4 [.A,.A,.B,.A] = rd uAABA_4 := extend .A expRA cuABA_4 _ huAABA_4
theorem huAABB_4 : ok (step rRA uABB_4) uAABB_4 = true := by decide +kernel
theorem cuAABB_4 : vectorT (get true) 4 [.A,.A,.B,.B] = rd uAABB_4 := extend .A expRA cuABB_4 _ huAABB_4
theorem huAABC_4 : ok (step rRA uABC_4) uAABC_4 = true := by decide +kernel
theorem cuAABC_4 : vectorT (get true) 4 [.A,.A,.B,.C] = rd uAABC_4 := extend .A expRA cuABC_4 _ huAABC_4
theorem huAACA_4 : ok (step rRA uACA_4) uAACA_4 = true := by decide +kernel
theorem cuAACA_4 : vectorT (get true) 4 [.A,.A,.C,.A] = rd uAACA_4 := extend .A expRA cuACA_4 _ huAACA_4
theorem huAACB_4 : ok (step rRA uACB_4) uAACB_4 = true := by decide +kernel
theorem cuAACB_4 : vectorT (get true) 4 [.A,.A,.C,.B] = rd uAACB_4 := extend .A expRA cuACB_4 _ huAACB_4
theorem huABAA_4 : ok (step rRA uBAA_4) uABAA_4 = true := by decide +kernel
theorem cuABAA_4 : vectorT (get true) 4 [.A,.B,.A,.A] = rd uABAA_4 := extend .A expRA cuBAA_4 _ huABAA_4
theorem huABAB_4 : ok (step rRA uBAB_4) uABAB_4 = true := by decide +kernel
theorem cuABAB_4 : vectorT (get true) 4 [.A,.B,.A,.B] = rd uABAB_4 := extend .A expRA cuBAB_4 _ huABAB_4
theorem huABAC_4 : ok (step rRA uBAC_4) uABAC_4 = true := by decide +kernel
theorem cuABAC_4 : vectorT (get true) 4 [.A,.B,.A,.C] = rd uABAC_4 := extend .A expRA cuBAC_4 _ huABAC_4
theorem huABBA_4 : ok (step rRA uBBA_4) uABBA_4 = true := by decide +kernel
theorem cuABBA_4 : vectorT (get true) 4 [.A,.B,.B,.A] = rd uABBA_4 := extend .A expRA cuBBA_4 _ huABBA_4
theorem huABBB_4 : ok (step rRA uBBB_4) uABBB_4 = true := by decide +kernel
theorem cuABBB_4 : vectorT (get true) 4 [.A,.B,.B,.B] = rd uABBB_4 := extend .A expRA cuBBB_4 _ huABBB_4
theorem huABBC_4 : ok (step rRA uBBC_4) uABBC_4 = true := by decide +kernel
theorem cuABBC_4 : vectorT (get true) 4 [.A,.B,.B,.C] = rd uABBC_4 := extend .A expRA cuBBC_4 _ huABBC_4
theorem huABCA_4 : ok (step rRA uBCA_4) uABCA_4 = true := by decide +kernel
theorem cuABCA_4 : vectorT (get true) 4 [.A,.B,.C,.A] = rd uABCA_4 := extend .A expRA cuBCA_4 _ huABCA_4
theorem huABCB_4 : ok (step rRA uBCB_4) uABCB_4 = true := by decide +kernel
theorem cuABCB_4 : vectorT (get true) 4 [.A,.B,.C,.B] = rd uABCB_4 := extend .A expRA cuBCB_4 _ huABCB_4
theorem huACAA_4 : ok (step rRA uCAA_4) uACAA_4 = true := by decide +kernel
theorem cuACAA_4 : vectorT (get true) 4 [.A,.C,.A,.A] = rd uACAA_4 := extend .A expRA cuCAA_4 _ huACAA_4
theorem huACAB_4 : ok (step rRA uCAB_4) uACAB_4 = true := by decide +kernel
theorem cuACAB_4 : vectorT (get true) 4 [.A,.C,.A,.B] = rd uACAB_4 := extend .A expRA cuCAB_4 _ huACAB_4
theorem huACBA_4 : ok (step rRA uCBA_4) uACBA_4 = true := by decide +kernel
theorem cuACBA_4 : vectorT (get true) 4 [.A,.C,.B,.A] = rd uACBA_4 := extend .A expRA cuCBA_4 _ huACBA_4
theorem huACBB_4 : ok (step rRA uCBB_4) uACBB_4 = true := by decide +kernel
theorem cuACBB_4 : vectorT (get true) 4 [.A,.C,.B,.B] = rd uACBB_4 := extend .A expRA cuCBB_4 _ huACBB_4
theorem huBAAA_4 : ok (step rRB uAAA_4) uBAAA_4 = true := by decide +kernel
theorem cuBAAA_4 : vectorT (get true) 4 [.B,.A,.A,.A] = rd uBAAA_4 := extend .B expRB cuAAA_4 _ huBAAA_4
theorem huBAAB_4 : ok (step rRB uAAB_4) uBAAB_4 = true := by decide +kernel
theorem cuBAAB_4 : vectorT (get true) 4 [.B,.A,.A,.B] = rd uBAAB_4 := extend .B expRB cuAAB_4 _ huBAAB_4
theorem huBAAC_4 : ok (step rRB uAAC_4) uBAAC_4 = true := by decide +kernel
theorem cuBAAC_4 : vectorT (get true) 4 [.B,.A,.A,.C] = rd uBAAC_4 := extend .B expRB cuAAC_4 _ huBAAC_4
theorem huBABA_4 : ok (step rRB uABA_4) uBABA_4 = true := by decide +kernel
theorem cuBABA_4 : vectorT (get true) 4 [.B,.A,.B,.A] = rd uBABA_4 := extend .B expRB cuABA_4 _ huBABA_4
theorem huBABB_4 : ok (step rRB uABB_4) uBABB_4 = true := by decide +kernel
theorem cuBABB_4 : vectorT (get true) 4 [.B,.A,.B,.B] = rd uBABB_4 := extend .B expRB cuABB_4 _ huBABB_4
theorem huBABC_4 : ok (step rRB uABC_4) uBABC_4 = true := by decide +kernel
theorem cuBABC_4 : vectorT (get true) 4 [.B,.A,.B,.C] = rd uBABC_4 := extend .B expRB cuABC_4 _ huBABC_4
theorem huBACA_4 : ok (step rRB uACA_4) uBACA_4 = true := by decide +kernel
theorem cuBACA_4 : vectorT (get true) 4 [.B,.A,.C,.A] = rd uBACA_4 := extend .B expRB cuACA_4 _ huBACA_4
theorem huBACB_4 : ok (step rRB uACB_4) uBACB_4 = true := by decide +kernel
theorem cuBACB_4 : vectorT (get true) 4 [.B,.A,.C,.B] = rd uBACB_4 := extend .B expRB cuACB_4 _ huBACB_4
theorem huBBAA_4 : ok (step rRB uBAA_4) uBBAA_4 = true := by decide +kernel
theorem cuBBAA_4 : vectorT (get true) 4 [.B,.B,.A,.A] = rd uBBAA_4 := extend .B expRB cuBAA_4 _ huBBAA_4
theorem huBBAB_4 : ok (step rRB uBAB_4) uBBAB_4 = true := by decide +kernel
theorem cuBBAB_4 : vectorT (get true) 4 [.B,.B,.A,.B] = rd uBBAB_4 := extend .B expRB cuBAB_4 _ huBBAB_4
theorem huBBAC_4 : ok (step rRB uBAC_4) uBBAC_4 = true := by decide +kernel
theorem cuBBAC_4 : vectorT (get true) 4 [.B,.B,.A,.C] = rd uBBAC_4 := extend .B expRB cuBAC_4 _ huBBAC_4
theorem huBBBA_4 : ok (step rRB uBBA_4) uBBBA_4 = true := by decide +kernel
theorem cuBBBA_4 : vectorT (get true) 4 [.B,.B,.B,.A] = rd uBBBA_4 := extend .B expRB cuBBA_4 _ huBBBA_4
theorem huBBBB_4 : ok (step rRB uBBB_4) uBBBB_4 = true := by decide +kernel
theorem cuBBBB_4 : vectorT (get true) 4 [.B,.B,.B,.B] = rd uBBBB_4 := extend .B expRB cuBBB_4 _ huBBBB_4
theorem huBBBC_4 : ok (step rRB uBBC_4) uBBBC_4 = true := by decide +kernel
theorem cuBBBC_4 : vectorT (get true) 4 [.B,.B,.B,.C] = rd uBBBC_4 := extend .B expRB cuBBC_4 _ huBBBC_4
theorem huBBCA_4 : ok (step rRB uBCA_4) uBBCA_4 = true := by decide +kernel
theorem cuBBCA_4 : vectorT (get true) 4 [.B,.B,.C,.A] = rd uBBCA_4 := extend .B expRB cuBCA_4 _ huBBCA_4
theorem huBBCB_4 : ok (step rRB uBCB_4) uBBCB_4 = true := by decide +kernel
theorem cuBBCB_4 : vectorT (get true) 4 [.B,.B,.C,.B] = rd uBBCB_4 := extend .B expRB cuBCB_4 _ huBBCB_4
theorem huBCAA_4 : ok (step rRB uCAA_4) uBCAA_4 = true := by decide +kernel
theorem cuBCAA_4 : vectorT (get true) 4 [.B,.C,.A,.A] = rd uBCAA_4 := extend .B expRB cuCAA_4 _ huBCAA_4
theorem huBCAB_4 : ok (step rRB uCAB_4) uBCAB_4 = true := by decide +kernel
theorem cuBCAB_4 : vectorT (get true) 4 [.B,.C,.A,.B] = rd uBCAB_4 := extend .B expRB cuCAB_4 _ huBCAB_4
theorem huBCBA_4 : ok (step rRB uCBA_4) uBCBA_4 = true := by decide +kernel
theorem cuBCBA_4 : vectorT (get true) 4 [.B,.C,.B,.A] = rd uBCBA_4 := extend .B expRB cuCBA_4 _ huBCBA_4
theorem huBCBB_4 : ok (step rRB uCBB_4) uBCBB_4 = true := by decide +kernel
theorem cuBCBB_4 : vectorT (get true) 4 [.B,.C,.B,.B] = rd uBCBB_4 := extend .B expRB cuCBB_4 _ huBCBB_4
theorem huCAAA_4 : ok (step rRC uAAA_4) uCAAA_4 = true := by decide +kernel
theorem cuCAAA_4 : vectorT (get true) 4 [.C,.A,.A,.A] = rd uCAAA_4 := extend .C expRC cuAAA_4 _ huCAAA_4
theorem huCAAB_4 : ok (step rRC uAAB_4) uCAAB_4 = true := by decide +kernel
theorem cuCAAB_4 : vectorT (get true) 4 [.C,.A,.A,.B] = rd uCAAB_4 := extend .C expRC cuAAB_4 _ huCAAB_4
theorem huCABA_4 : ok (step rRC uABA_4) uCABA_4 = true := by decide +kernel
theorem cuCABA_4 : vectorT (get true) 4 [.C,.A,.B,.A] = rd uCABA_4 := extend .C expRC cuABA_4 _ huCABA_4
theorem huCABB_4 : ok (step rRC uABB_4) uCABB_4 = true := by decide +kernel
theorem cuCABB_4 : vectorT (get true) 4 [.C,.A,.B,.B] = rd uCABB_4 := extend .C expRC cuABB_4 _ huCABB_4
theorem huCBAA_4 : ok (step rRC uBAA_4) uCBAA_4 = true := by decide +kernel
theorem cuCBAA_4 : vectorT (get true) 4 [.C,.B,.A,.A] = rd uCBAA_4 := extend .C expRC cuBAA_4 _ huCBAA_4
theorem huCBAB_4 : ok (step rRC uBAB_4) uCBAB_4 = true := by decide +kernel
theorem cuCBAB_4 : vectorT (get true) 4 [.C,.B,.A,.B] = rd uCBAB_4 := extend .C expRC cuBAB_4 _ huCBAB_4
theorem huCBBA_4 : ok (step rRC uBBA_4) uCBBA_4 = true := by decide +kernel
theorem cuCBBA_4 : vectorT (get true) 4 [.C,.B,.B,.A] = rd uCBBA_4 := extend .C expRC cuBBA_4 _ huCBBA_4
theorem huCBBB_4 : ok (step rRC uBBB_4) uCBBB_4 = true := by decide +kernel
theorem cuCBBB_4 : vectorT (get true) 4 [.C,.B,.B,.B] = rd uCBBB_4 := extend .C expRC cuBBB_4 _ huCBBB_4
end Kinetic.Uniform.Grid.Fast.VI
