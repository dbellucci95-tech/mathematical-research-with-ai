import VIProofRA
import VIProofRB
import VIProofRC
import VIEntries
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem cu_2 : vectorT (get true) 2 [] = rd u_2 := empty true 2
theorem huA_2 : ok (step rRA u_2) uA_2 = true := by decide +kernel
theorem cuA_2 : vectorT (get true) 2 [.A] = rd uA_2 := extend .A expRA cu_2 _ huA_2
theorem huB_2 : ok (step rRB u_2) uB_2 = true := by decide +kernel
theorem cuB_2 : vectorT (get true) 2 [.B] = rd uB_2 := extend .B expRB cu_2 _ huB_2
theorem huC_2 : ok (step rRC u_2) uC_2 = true := by decide +kernel
theorem cuC_2 : vectorT (get true) 2 [.C] = rd uC_2 := extend .C expRC cu_2 _ huC_2
theorem huAA_2 : ok (step rRA uA_2) uAA_2 = true := by decide +kernel
theorem cuAA_2 : vectorT (get true) 2 [.A,.A] = rd uAA_2 := extend .A expRA cuA_2 _ huAA_2
theorem huAB_2 : ok (step rRA uB_2) uAB_2 = true := by decide +kernel
theorem cuAB_2 : vectorT (get true) 2 [.A,.B] = rd uAB_2 := extend .A expRA cuB_2 _ huAB_2
theorem huAC_2 : ok (step rRA uC_2) uAC_2 = true := by decide +kernel
theorem cuAC_2 : vectorT (get true) 2 [.A,.C] = rd uAC_2 := extend .A expRA cuC_2 _ huAC_2
theorem huBA_2 : ok (step rRB uA_2) uBA_2 = true := by decide +kernel
theorem cuBA_2 : vectorT (get true) 2 [.B,.A] = rd uBA_2 := extend .B expRB cuA_2 _ huBA_2
theorem huBB_2 : ok (step rRB uB_2) uBB_2 = true := by decide +kernel
theorem cuBB_2 : vectorT (get true) 2 [.B,.B] = rd uBB_2 := extend .B expRB cuB_2 _ huBB_2
theorem huBC_2 : ok (step rRB uC_2) uBC_2 = true := by decide +kernel
theorem cuBC_2 : vectorT (get true) 2 [.B,.C] = rd uBC_2 := extend .B expRB cuC_2 _ huBC_2
theorem huCA_2 : ok (step rRC uA_2) uCA_2 = true := by decide +kernel
theorem cuCA_2 : vectorT (get true) 2 [.C,.A] = rd uCA_2 := extend .C expRC cuA_2 _ huCA_2
theorem huCB_2 : ok (step rRC uB_2) uCB_2 = true := by decide +kernel
theorem cuCB_2 : vectorT (get true) 2 [.C,.B] = rd uCB_2 := extend .C expRC cuB_2 _ huCB_2
theorem huAAA_2 : ok (step rRA uAA_2) uAAA_2 = true := by decide +kernel
theorem cuAAA_2 : vectorT (get true) 2 [.A,.A,.A] = rd uAAA_2 := extend .A expRA cuAA_2 _ huAAA_2
theorem huAAB_2 : ok (step rRA uAB_2) uAAB_2 = true := by decide +kernel
theorem cuAAB_2 : vectorT (get true) 2 [.A,.A,.B] = rd uAAB_2 := extend .A expRA cuAB_2 _ huAAB_2
theorem huAAC_2 : ok (step rRA uAC_2) uAAC_2 = true := by decide +kernel
theorem cuAAC_2 : vectorT (get true) 2 [.A,.A,.C] = rd uAAC_2 := extend .A expRA cuAC_2 _ huAAC_2
theorem huABA_2 : ok (step rRA uBA_2) uABA_2 = true := by decide +kernel
theorem cuABA_2 : vectorT (get true) 2 [.A,.B,.A] = rd uABA_2 := extend .A expRA cuBA_2 _ huABA_2
theorem huABB_2 : ok (step rRA uBB_2) uABB_2 = true := by decide +kernel
theorem cuABB_2 : vectorT (get true) 2 [.A,.B,.B] = rd uABB_2 := extend .A expRA cuBB_2 _ huABB_2
theorem huABC_2 : ok (step rRA uBC_2) uABC_2 = true := by decide +kernel
theorem cuABC_2 : vectorT (get true) 2 [.A,.B,.C] = rd uABC_2 := extend .A expRA cuBC_2 _ huABC_2
theorem huACA_2 : ok (step rRA uCA_2) uACA_2 = true := by decide +kernel
theorem cuACA_2 : vectorT (get true) 2 [.A,.C,.A] = rd uACA_2 := extend .A expRA cuCA_2 _ huACA_2
theorem huACB_2 : ok (step rRA uCB_2) uACB_2 = true := by decide +kernel
theorem cuACB_2 : vectorT (get true) 2 [.A,.C,.B] = rd uACB_2 := extend .A expRA cuCB_2 _ huACB_2
theorem huBAA_2 : ok (step rRB uAA_2) uBAA_2 = true := by decide +kernel
theorem cuBAA_2 : vectorT (get true) 2 [.B,.A,.A] = rd uBAA_2 := extend .B expRB cuAA_2 _ huBAA_2
theorem huBAB_2 : ok (step rRB uAB_2) uBAB_2 = true := by decide +kernel
theorem cuBAB_2 : vectorT (get true) 2 [.B,.A,.B] = rd uBAB_2 := extend .B expRB cuAB_2 _ huBAB_2
theorem huBAC_2 : ok (step rRB uAC_2) uBAC_2 = true := by decide +kernel
theorem cuBAC_2 : vectorT (get true) 2 [.B,.A,.C] = rd uBAC_2 := extend .B expRB cuAC_2 _ huBAC_2
theorem huBBA_2 : ok (step rRB uBA_2) uBBA_2 = true := by decide +kernel
theorem cuBBA_2 : vectorT (get true) 2 [.B,.B,.A] = rd uBBA_2 := extend .B expRB cuBA_2 _ huBBA_2
theorem huBBB_2 : ok (step rRB uBB_2) uBBB_2 = true := by decide +kernel
theorem cuBBB_2 : vectorT (get true) 2 [.B,.B,.B] = rd uBBB_2 := extend .B expRB cuBB_2 _ huBBB_2
theorem huBBC_2 : ok (step rRB uBC_2) uBBC_2 = true := by decide +kernel
theorem cuBBC_2 : vectorT (get true) 2 [.B,.B,.C] = rd uBBC_2 := extend .B expRB cuBC_2 _ huBBC_2
theorem huBCA_2 : ok (step rRB uCA_2) uBCA_2 = true := by decide +kernel
theorem cuBCA_2 : vectorT (get true) 2 [.B,.C,.A] = rd uBCA_2 := extend .B expRB cuCA_2 _ huBCA_2
theorem huBCB_2 : ok (step rRB uCB_2) uBCB_2 = true := by decide +kernel
theorem cuBCB_2 : vectorT (get true) 2 [.B,.C,.B] = rd uBCB_2 := extend .B expRB cuCB_2 _ huBCB_2
theorem huCAA_2 : ok (step rRC uAA_2) uCAA_2 = true := by decide +kernel
theorem cuCAA_2 : vectorT (get true) 2 [.C,.A,.A] = rd uCAA_2 := extend .C expRC cuAA_2 _ huCAA_2
theorem huCAB_2 : ok (step rRC uAB_2) uCAB_2 = true := by decide +kernel
theorem cuCAB_2 : vectorT (get true) 2 [.C,.A,.B] = rd uCAB_2 := extend .C expRC cuAB_2 _ huCAB_2
theorem huCBA_2 : ok (step rRC uBA_2) uCBA_2 = true := by decide +kernel
theorem cuCBA_2 : vectorT (get true) 2 [.C,.B,.A] = rd uCBA_2 := extend .C expRC cuBA_2 _ huCBA_2
theorem huCBB_2 : ok (step rRC uBB_2) uCBB_2 = true := by decide +kernel
theorem cuCBB_2 : vectorT (get true) 2 [.C,.B,.B] = rd uCBB_2 := extend .C expRC cuBB_2 _ huCBB_2
theorem huAAAA_2 : ok (step rRA uAAA_2) uAAAA_2 = true := by decide +kernel
theorem cuAAAA_2 : vectorT (get true) 2 [.A,.A,.A,.A] = rd uAAAA_2 := extend .A expRA cuAAA_2 _ huAAAA_2
theorem huAAAB_2 : ok (step rRA uAAB_2) uAAAB_2 = true := by decide +kernel
theorem cuAAAB_2 : vectorT (get true) 2 [.A,.A,.A,.B] = rd uAAAB_2 := extend .A expRA cuAAB_2 _ huAAAB_2
theorem huAAAC_2 : ok (step rRA uAAC_2) uAAAC_2 = true := by decide +kernel
theorem cuAAAC_2 : vectorT (get true) 2 [.A,.A,.A,.C] = rd uAAAC_2 := extend .A expRA cuAAC_2 _ huAAAC_2
theorem huAABA_2 : ok (step rRA uABA_2) uAABA_2 = true := by decide +kernel
theorem cuAABA_2 : vectorT (get true) 2 [.A,.A,.B,.A] = rd uAABA_2 := extend .A expRA cuABA_2 _ huAABA_2
theorem huAABB_2 : ok (step rRA uABB_2) uAABB_2 = true := by decide +kernel
theorem cuAABB_2 : vectorT (get true) 2 [.A,.A,.B,.B] = rd uAABB_2 := extend .A expRA cuABB_2 _ huAABB_2
theorem huAABC_2 : ok (step rRA uABC_2) uAABC_2 = true := by decide +kernel
theorem cuAABC_2 : vectorT (get true) 2 [.A,.A,.B,.C] = rd uAABC_2 := extend .A expRA cuABC_2 _ huAABC_2
theorem huAACA_2 : ok (step rRA uACA_2) uAACA_2 = true := by decide +kernel
theorem cuAACA_2 : vectorT (get true) 2 [.A,.A,.C,.A] = rd uAACA_2 := extend .A expRA cuACA_2 _ huAACA_2
theorem huAACB_2 : ok (step rRA uACB_2) uAACB_2 = true := by decide +kernel
theorem cuAACB_2 : vectorT (get true) 2 [.A,.A,.C,.B] = rd uAACB_2 := extend .A expRA cuACB_2 _ huAACB_2
theorem huABAA_2 : ok (step rRA uBAA_2) uABAA_2 = true := by decide +kernel
theorem cuABAA_2 : vectorT (get true) 2 [.A,.B,.A,.A] = rd uABAA_2 := extend .A expRA cuBAA_2 _ huABAA_2
theorem huABAB_2 : ok (step rRA uBAB_2) uABAB_2 = true := by decide +kernel
theorem cuABAB_2 : vectorT (get true) 2 [.A,.B,.A,.B] = rd uABAB_2 := extend .A expRA cuBAB_2 _ huABAB_2
theorem huABAC_2 : ok (step rRA uBAC_2) uABAC_2 = true := by decide +kernel
theorem cuABAC_2 : vectorT (get true) 2 [.A,.B,.A,.C] = rd uABAC_2 := extend .A expRA cuBAC_2 _ huABAC_2
theorem huABBA_2 : ok (step rRA uBBA_2) uABBA_2 = true := by decide +kernel
theorem cuABBA_2 : vectorT (get true) 2 [.A,.B,.B,.A] = rd uABBA_2 := extend .A expRA cuBBA_2 _ huABBA_2
theorem huABBB_2 : ok (step rRA uBBB_2) uABBB_2 = true := by decide +kernel
theorem cuABBB_2 : vectorT (get true) 2 [.A,.B,.B,.B] = rd uABBB_2 := extend .A expRA cuBBB_2 _ huABBB_2
theorem huABBC_2 : ok (step rRA uBBC_2) uABBC_2 = true := by decide +kernel
theorem cuABBC_2 : vectorT (get true) 2 [.A,.B,.B,.C] = rd uABBC_2 := extend .A expRA cuBBC_2 _ huABBC_2
theorem huABCA_2 : ok (step rRA uBCA_2) uABCA_2 = true := by decide +kernel
theorem cuABCA_2 : vectorT (get true) 2 [.A,.B,.C,.A] = rd uABCA_2 := extend .A expRA cuBCA_2 _ huABCA_2
theorem huABCB_2 : ok (step rRA uBCB_2) uABCB_2 = true := by decide +kernel
theorem cuABCB_2 : vectorT (get true) 2 [.A,.B,.C,.B] = rd uABCB_2 := extend .A expRA cuBCB_2 _ huABCB_2
theorem huACAA_2 : ok (step rRA uCAA_2) uACAA_2 = true := by decide +kernel
theorem cuACAA_2 : vectorT (get true) 2 [.A,.C,.A,.A] = rd uACAA_2 := extend .A expRA cuCAA_2 _ huACAA_2
theorem huACAB_2 : ok (step rRA uCAB_2) uACAB_2 = true := by decide +kernel
theorem cuACAB_2 : vectorT (get true) 2 [.A,.C,.A,.B] = rd uACAB_2 := extend .A expRA cuCAB_2 _ huACAB_2
theorem huACBA_2 : ok (step rRA uCBA_2) uACBA_2 = true := by decide +kernel
theorem cuACBA_2 : vectorT (get true) 2 [.A,.C,.B,.A] = rd uACBA_2 := extend .A expRA cuCBA_2 _ huACBA_2
theorem huACBB_2 : ok (step rRA uCBB_2) uACBB_2 = true := by decide +kernel
theorem cuACBB_2 : vectorT (get true) 2 [.A,.C,.B,.B] = rd uACBB_2 := extend .A expRA cuCBB_2 _ huACBB_2
theorem huBAAA_2 : ok (step rRB uAAA_2) uBAAA_2 = true := by decide +kernel
theorem cuBAAA_2 : vectorT (get true) 2 [.B,.A,.A,.A] = rd uBAAA_2 := extend .B expRB cuAAA_2 _ huBAAA_2
theorem huBAAB_2 : ok (step rRB uAAB_2) uBAAB_2 = true := by decide +kernel
theorem cuBAAB_2 : vectorT (get true) 2 [.B,.A,.A,.B] = rd uBAAB_2 := extend .B expRB cuAAB_2 _ huBAAB_2
theorem huBAAC_2 : ok (step rRB uAAC_2) uBAAC_2 = true := by decide +kernel
theorem cuBAAC_2 : vectorT (get true) 2 [.B,.A,.A,.C] = rd uBAAC_2 := extend .B expRB cuAAC_2 _ huBAAC_2
theorem huBABA_2 : ok (step rRB uABA_2) uBABA_2 = true := by decide +kernel
theorem cuBABA_2 : vectorT (get true) 2 [.B,.A,.B,.A] = rd uBABA_2 := extend .B expRB cuABA_2 _ huBABA_2
theorem huBABB_2 : ok (step rRB uABB_2) uBABB_2 = true := by decide +kernel
theorem cuBABB_2 : vectorT (get true) 2 [.B,.A,.B,.B] = rd uBABB_2 := extend .B expRB cuABB_2 _ huBABB_2
theorem huBABC_2 : ok (step rRB uABC_2) uBABC_2 = true := by decide +kernel
theorem cuBABC_2 : vectorT (get true) 2 [.B,.A,.B,.C] = rd uBABC_2 := extend .B expRB cuABC_2 _ huBABC_2
theorem huBACA_2 : ok (step rRB uACA_2) uBACA_2 = true := by decide +kernel
theorem cuBACA_2 : vectorT (get true) 2 [.B,.A,.C,.A] = rd uBACA_2 := extend .B expRB cuACA_2 _ huBACA_2
theorem huBACB_2 : ok (step rRB uACB_2) uBACB_2 = true := by decide +kernel
theorem cuBACB_2 : vectorT (get true) 2 [.B,.A,.C,.B] = rd uBACB_2 := extend .B expRB cuACB_2 _ huBACB_2
theorem huBBAA_2 : ok (step rRB uBAA_2) uBBAA_2 = true := by decide +kernel
theorem cuBBAA_2 : vectorT (get true) 2 [.B,.B,.A,.A] = rd uBBAA_2 := extend .B expRB cuBAA_2 _ huBBAA_2
theorem huBBAB_2 : ok (step rRB uBAB_2) uBBAB_2 = true := by decide +kernel
theorem cuBBAB_2 : vectorT (get true) 2 [.B,.B,.A,.B] = rd uBBAB_2 := extend .B expRB cuBAB_2 _ huBBAB_2
theorem huBBAC_2 : ok (step rRB uBAC_2) uBBAC_2 = true := by decide +kernel
theorem cuBBAC_2 : vectorT (get true) 2 [.B,.B,.A,.C] = rd uBBAC_2 := extend .B expRB cuBAC_2 _ huBBAC_2
theorem huBBBA_2 : ok (step rRB uBBA_2) uBBBA_2 = true := by decide +kernel
theorem cuBBBA_2 : vectorT (get true) 2 [.B,.B,.B,.A] = rd uBBBA_2 := extend .B expRB cuBBA_2 _ huBBBA_2
theorem huBBBB_2 : ok (step rRB uBBB_2) uBBBB_2 = true := by decide +kernel
theorem cuBBBB_2 : vectorT (get true) 2 [.B,.B,.B,.B] = rd uBBBB_2 := extend .B expRB cuBBB_2 _ huBBBB_2
theorem huBBBC_2 : ok (step rRB uBBC_2) uBBBC_2 = true := by decide +kernel
theorem cuBBBC_2 : vectorT (get true) 2 [.B,.B,.B,.C] = rd uBBBC_2 := extend .B expRB cuBBC_2 _ huBBBC_2
theorem huBBCA_2 : ok (step rRB uBCA_2) uBBCA_2 = true := by decide +kernel
theorem cuBBCA_2 : vectorT (get true) 2 [.B,.B,.C,.A] = rd uBBCA_2 := extend .B expRB cuBCA_2 _ huBBCA_2
theorem huBBCB_2 : ok (step rRB uBCB_2) uBBCB_2 = true := by decide +kernel
theorem cuBBCB_2 : vectorT (get true) 2 [.B,.B,.C,.B] = rd uBBCB_2 := extend .B expRB cuBCB_2 _ huBBCB_2
theorem huBCAA_2 : ok (step rRB uCAA_2) uBCAA_2 = true := by decide +kernel
theorem cuBCAA_2 : vectorT (get true) 2 [.B,.C,.A,.A] = rd uBCAA_2 := extend .B expRB cuCAA_2 _ huBCAA_2
theorem huBCAB_2 : ok (step rRB uCAB_2) uBCAB_2 = true := by decide +kernel
theorem cuBCAB_2 : vectorT (get true) 2 [.B,.C,.A,.B] = rd uBCAB_2 := extend .B expRB cuCAB_2 _ huBCAB_2
theorem huBCBA_2 : ok (step rRB uCBA_2) uBCBA_2 = true := by decide +kernel
theorem cuBCBA_2 : vectorT (get true) 2 [.B,.C,.B,.A] = rd uBCBA_2 := extend .B expRB cuCBA_2 _ huBCBA_2
theorem huBCBB_2 : ok (step rRB uCBB_2) uBCBB_2 = true := by decide +kernel
theorem cuBCBB_2 : vectorT (get true) 2 [.B,.C,.B,.B] = rd uBCBB_2 := extend .B expRB cuCBB_2 _ huBCBB_2
theorem huCAAA_2 : ok (step rRC uAAA_2) uCAAA_2 = true := by decide +kernel
theorem cuCAAA_2 : vectorT (get true) 2 [.C,.A,.A,.A] = rd uCAAA_2 := extend .C expRC cuAAA_2 _ huCAAA_2
theorem huCAAB_2 : ok (step rRC uAAB_2) uCAAB_2 = true := by decide +kernel
theorem cuCAAB_2 : vectorT (get true) 2 [.C,.A,.A,.B] = rd uCAAB_2 := extend .C expRC cuAAB_2 _ huCAAB_2
theorem huCABA_2 : ok (step rRC uABA_2) uCABA_2 = true := by decide +kernel
theorem cuCABA_2 : vectorT (get true) 2 [.C,.A,.B,.A] = rd uCABA_2 := extend .C expRC cuABA_2 _ huCABA_2
theorem huCABB_2 : ok (step rRC uABB_2) uCABB_2 = true := by decide +kernel
theorem cuCABB_2 : vectorT (get true) 2 [.C,.A,.B,.B] = rd uCABB_2 := extend .C expRC cuABB_2 _ huCABB_2
theorem huCBAA_2 : ok (step rRC uBAA_2) uCBAA_2 = true := by decide +kernel
theorem cuCBAA_2 : vectorT (get true) 2 [.C,.B,.A,.A] = rd uCBAA_2 := extend .C expRC cuBAA_2 _ huCBAA_2
theorem huCBAB_2 : ok (step rRC uBAB_2) uCBAB_2 = true := by decide +kernel
theorem cuCBAB_2 : vectorT (get true) 2 [.C,.B,.A,.B] = rd uCBAB_2 := extend .C expRC cuBAB_2 _ huCBAB_2
theorem huCBBA_2 : ok (step rRC uBBA_2) uCBBA_2 = true := by decide +kernel
theorem cuCBBA_2 : vectorT (get true) 2 [.C,.B,.B,.A] = rd uCBBA_2 := extend .C expRC cuBBA_2 _ huCBBA_2
theorem huCBBB_2 : ok (step rRC uBBB_2) uCBBB_2 = true := by decide +kernel
theorem cuCBBB_2 : vectorT (get true) 2 [.C,.B,.B,.B] = rd uCBBB_2 := extend .C expRC cuBBB_2 _ huCBBB_2
end Kinetic.Uniform.Grid.Fast.VI
