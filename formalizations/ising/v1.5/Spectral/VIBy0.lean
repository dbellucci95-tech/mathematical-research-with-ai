import VIProofRA
import VIProofRB
import VIProofRC
import VIEntries
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem cu_0 : vectorT (get true) 0 [] = rd u_0 := empty true 0
theorem huA_0 : ok (step rRA u_0) uA_0 = true := by decide +kernel
theorem cuA_0 : vectorT (get true) 0 [.A] = rd uA_0 := extend .A expRA cu_0 _ huA_0
theorem huB_0 : ok (step rRB u_0) uB_0 = true := by decide +kernel
theorem cuB_0 : vectorT (get true) 0 [.B] = rd uB_0 := extend .B expRB cu_0 _ huB_0
theorem huC_0 : ok (step rRC u_0) uC_0 = true := by decide +kernel
theorem cuC_0 : vectorT (get true) 0 [.C] = rd uC_0 := extend .C expRC cu_0 _ huC_0
theorem huAA_0 : ok (step rRA uA_0) uAA_0 = true := by decide +kernel
theorem cuAA_0 : vectorT (get true) 0 [.A,.A] = rd uAA_0 := extend .A expRA cuA_0 _ huAA_0
theorem huAB_0 : ok (step rRA uB_0) uAB_0 = true := by decide +kernel
theorem cuAB_0 : vectorT (get true) 0 [.A,.B] = rd uAB_0 := extend .A expRA cuB_0 _ huAB_0
theorem huAC_0 : ok (step rRA uC_0) uAC_0 = true := by decide +kernel
theorem cuAC_0 : vectorT (get true) 0 [.A,.C] = rd uAC_0 := extend .A expRA cuC_0 _ huAC_0
theorem huBA_0 : ok (step rRB uA_0) uBA_0 = true := by decide +kernel
theorem cuBA_0 : vectorT (get true) 0 [.B,.A] = rd uBA_0 := extend .B expRB cuA_0 _ huBA_0
theorem huBB_0 : ok (step rRB uB_0) uBB_0 = true := by decide +kernel
theorem cuBB_0 : vectorT (get true) 0 [.B,.B] = rd uBB_0 := extend .B expRB cuB_0 _ huBB_0
theorem huBC_0 : ok (step rRB uC_0) uBC_0 = true := by decide +kernel
theorem cuBC_0 : vectorT (get true) 0 [.B,.C] = rd uBC_0 := extend .B expRB cuC_0 _ huBC_0
theorem huCA_0 : ok (step rRC uA_0) uCA_0 = true := by decide +kernel
theorem cuCA_0 : vectorT (get true) 0 [.C,.A] = rd uCA_0 := extend .C expRC cuA_0 _ huCA_0
theorem huCB_0 : ok (step rRC uB_0) uCB_0 = true := by decide +kernel
theorem cuCB_0 : vectorT (get true) 0 [.C,.B] = rd uCB_0 := extend .C expRC cuB_0 _ huCB_0
theorem huAAA_0 : ok (step rRA uAA_0) uAAA_0 = true := by decide +kernel
theorem cuAAA_0 : vectorT (get true) 0 [.A,.A,.A] = rd uAAA_0 := extend .A expRA cuAA_0 _ huAAA_0
theorem huAAB_0 : ok (step rRA uAB_0) uAAB_0 = true := by decide +kernel
theorem cuAAB_0 : vectorT (get true) 0 [.A,.A,.B] = rd uAAB_0 := extend .A expRA cuAB_0 _ huAAB_0
theorem huAAC_0 : ok (step rRA uAC_0) uAAC_0 = true := by decide +kernel
theorem cuAAC_0 : vectorT (get true) 0 [.A,.A,.C] = rd uAAC_0 := extend .A expRA cuAC_0 _ huAAC_0
theorem huABA_0 : ok (step rRA uBA_0) uABA_0 = true := by decide +kernel
theorem cuABA_0 : vectorT (get true) 0 [.A,.B,.A] = rd uABA_0 := extend .A expRA cuBA_0 _ huABA_0
theorem huABB_0 : ok (step rRA uBB_0) uABB_0 = true := by decide +kernel
theorem cuABB_0 : vectorT (get true) 0 [.A,.B,.B] = rd uABB_0 := extend .A expRA cuBB_0 _ huABB_0
theorem huABC_0 : ok (step rRA uBC_0) uABC_0 = true := by decide +kernel
theorem cuABC_0 : vectorT (get true) 0 [.A,.B,.C] = rd uABC_0 := extend .A expRA cuBC_0 _ huABC_0
theorem huACA_0 : ok (step rRA uCA_0) uACA_0 = true := by decide +kernel
theorem cuACA_0 : vectorT (get true) 0 [.A,.C,.A] = rd uACA_0 := extend .A expRA cuCA_0 _ huACA_0
theorem huACB_0 : ok (step rRA uCB_0) uACB_0 = true := by decide +kernel
theorem cuACB_0 : vectorT (get true) 0 [.A,.C,.B] = rd uACB_0 := extend .A expRA cuCB_0 _ huACB_0
theorem huBAA_0 : ok (step rRB uAA_0) uBAA_0 = true := by decide +kernel
theorem cuBAA_0 : vectorT (get true) 0 [.B,.A,.A] = rd uBAA_0 := extend .B expRB cuAA_0 _ huBAA_0
theorem huBAB_0 : ok (step rRB uAB_0) uBAB_0 = true := by decide +kernel
theorem cuBAB_0 : vectorT (get true) 0 [.B,.A,.B] = rd uBAB_0 := extend .B expRB cuAB_0 _ huBAB_0
theorem huBAC_0 : ok (step rRB uAC_0) uBAC_0 = true := by decide +kernel
theorem cuBAC_0 : vectorT (get true) 0 [.B,.A,.C] = rd uBAC_0 := extend .B expRB cuAC_0 _ huBAC_0
theorem huBBA_0 : ok (step rRB uBA_0) uBBA_0 = true := by decide +kernel
theorem cuBBA_0 : vectorT (get true) 0 [.B,.B,.A] = rd uBBA_0 := extend .B expRB cuBA_0 _ huBBA_0
theorem huBBB_0 : ok (step rRB uBB_0) uBBB_0 = true := by decide +kernel
theorem cuBBB_0 : vectorT (get true) 0 [.B,.B,.B] = rd uBBB_0 := extend .B expRB cuBB_0 _ huBBB_0
theorem huBBC_0 : ok (step rRB uBC_0) uBBC_0 = true := by decide +kernel
theorem cuBBC_0 : vectorT (get true) 0 [.B,.B,.C] = rd uBBC_0 := extend .B expRB cuBC_0 _ huBBC_0
theorem huBCA_0 : ok (step rRB uCA_0) uBCA_0 = true := by decide +kernel
theorem cuBCA_0 : vectorT (get true) 0 [.B,.C,.A] = rd uBCA_0 := extend .B expRB cuCA_0 _ huBCA_0
theorem huBCB_0 : ok (step rRB uCB_0) uBCB_0 = true := by decide +kernel
theorem cuBCB_0 : vectorT (get true) 0 [.B,.C,.B] = rd uBCB_0 := extend .B expRB cuCB_0 _ huBCB_0
theorem huCAA_0 : ok (step rRC uAA_0) uCAA_0 = true := by decide +kernel
theorem cuCAA_0 : vectorT (get true) 0 [.C,.A,.A] = rd uCAA_0 := extend .C expRC cuAA_0 _ huCAA_0
theorem huCAB_0 : ok (step rRC uAB_0) uCAB_0 = true := by decide +kernel
theorem cuCAB_0 : vectorT (get true) 0 [.C,.A,.B] = rd uCAB_0 := extend .C expRC cuAB_0 _ huCAB_0
theorem huCBA_0 : ok (step rRC uBA_0) uCBA_0 = true := by decide +kernel
theorem cuCBA_0 : vectorT (get true) 0 [.C,.B,.A] = rd uCBA_0 := extend .C expRC cuBA_0 _ huCBA_0
theorem huCBB_0 : ok (step rRC uBB_0) uCBB_0 = true := by decide +kernel
theorem cuCBB_0 : vectorT (get true) 0 [.C,.B,.B] = rd uCBB_0 := extend .C expRC cuBB_0 _ huCBB_0
theorem huAAAA_0 : ok (step rRA uAAA_0) uAAAA_0 = true := by decide +kernel
theorem cuAAAA_0 : vectorT (get true) 0 [.A,.A,.A,.A] = rd uAAAA_0 := extend .A expRA cuAAA_0 _ huAAAA_0
theorem huAAAB_0 : ok (step rRA uAAB_0) uAAAB_0 = true := by decide +kernel
theorem cuAAAB_0 : vectorT (get true) 0 [.A,.A,.A,.B] = rd uAAAB_0 := extend .A expRA cuAAB_0 _ huAAAB_0
theorem huAAAC_0 : ok (step rRA uAAC_0) uAAAC_0 = true := by decide +kernel
theorem cuAAAC_0 : vectorT (get true) 0 [.A,.A,.A,.C] = rd uAAAC_0 := extend .A expRA cuAAC_0 _ huAAAC_0
theorem huAABA_0 : ok (step rRA uABA_0) uAABA_0 = true := by decide +kernel
theorem cuAABA_0 : vectorT (get true) 0 [.A,.A,.B,.A] = rd uAABA_0 := extend .A expRA cuABA_0 _ huAABA_0
theorem huAABB_0 : ok (step rRA uABB_0) uAABB_0 = true := by decide +kernel
theorem cuAABB_0 : vectorT (get true) 0 [.A,.A,.B,.B] = rd uAABB_0 := extend .A expRA cuABB_0 _ huAABB_0
theorem huAABC_0 : ok (step rRA uABC_0) uAABC_0 = true := by decide +kernel
theorem cuAABC_0 : vectorT (get true) 0 [.A,.A,.B,.C] = rd uAABC_0 := extend .A expRA cuABC_0 _ huAABC_0
theorem huAACA_0 : ok (step rRA uACA_0) uAACA_0 = true := by decide +kernel
theorem cuAACA_0 : vectorT (get true) 0 [.A,.A,.C,.A] = rd uAACA_0 := extend .A expRA cuACA_0 _ huAACA_0
theorem huAACB_0 : ok (step rRA uACB_0) uAACB_0 = true := by decide +kernel
theorem cuAACB_0 : vectorT (get true) 0 [.A,.A,.C,.B] = rd uAACB_0 := extend .A expRA cuACB_0 _ huAACB_0
theorem huABAA_0 : ok (step rRA uBAA_0) uABAA_0 = true := by decide +kernel
theorem cuABAA_0 : vectorT (get true) 0 [.A,.B,.A,.A] = rd uABAA_0 := extend .A expRA cuBAA_0 _ huABAA_0
theorem huABAB_0 : ok (step rRA uBAB_0) uABAB_0 = true := by decide +kernel
theorem cuABAB_0 : vectorT (get true) 0 [.A,.B,.A,.B] = rd uABAB_0 := extend .A expRA cuBAB_0 _ huABAB_0
theorem huABAC_0 : ok (step rRA uBAC_0) uABAC_0 = true := by decide +kernel
theorem cuABAC_0 : vectorT (get true) 0 [.A,.B,.A,.C] = rd uABAC_0 := extend .A expRA cuBAC_0 _ huABAC_0
theorem huABBA_0 : ok (step rRA uBBA_0) uABBA_0 = true := by decide +kernel
theorem cuABBA_0 : vectorT (get true) 0 [.A,.B,.B,.A] = rd uABBA_0 := extend .A expRA cuBBA_0 _ huABBA_0
theorem huABBB_0 : ok (step rRA uBBB_0) uABBB_0 = true := by decide +kernel
theorem cuABBB_0 : vectorT (get true) 0 [.A,.B,.B,.B] = rd uABBB_0 := extend .A expRA cuBBB_0 _ huABBB_0
theorem huABBC_0 : ok (step rRA uBBC_0) uABBC_0 = true := by decide +kernel
theorem cuABBC_0 : vectorT (get true) 0 [.A,.B,.B,.C] = rd uABBC_0 := extend .A expRA cuBBC_0 _ huABBC_0
theorem huABCA_0 : ok (step rRA uBCA_0) uABCA_0 = true := by decide +kernel
theorem cuABCA_0 : vectorT (get true) 0 [.A,.B,.C,.A] = rd uABCA_0 := extend .A expRA cuBCA_0 _ huABCA_0
theorem huABCB_0 : ok (step rRA uBCB_0) uABCB_0 = true := by decide +kernel
theorem cuABCB_0 : vectorT (get true) 0 [.A,.B,.C,.B] = rd uABCB_0 := extend .A expRA cuBCB_0 _ huABCB_0
theorem huACAA_0 : ok (step rRA uCAA_0) uACAA_0 = true := by decide +kernel
theorem cuACAA_0 : vectorT (get true) 0 [.A,.C,.A,.A] = rd uACAA_0 := extend .A expRA cuCAA_0 _ huACAA_0
theorem huACAB_0 : ok (step rRA uCAB_0) uACAB_0 = true := by decide +kernel
theorem cuACAB_0 : vectorT (get true) 0 [.A,.C,.A,.B] = rd uACAB_0 := extend .A expRA cuCAB_0 _ huACAB_0
theorem huACBA_0 : ok (step rRA uCBA_0) uACBA_0 = true := by decide +kernel
theorem cuACBA_0 : vectorT (get true) 0 [.A,.C,.B,.A] = rd uACBA_0 := extend .A expRA cuCBA_0 _ huACBA_0
theorem huACBB_0 : ok (step rRA uCBB_0) uACBB_0 = true := by decide +kernel
theorem cuACBB_0 : vectorT (get true) 0 [.A,.C,.B,.B] = rd uACBB_0 := extend .A expRA cuCBB_0 _ huACBB_0
theorem huBAAA_0 : ok (step rRB uAAA_0) uBAAA_0 = true := by decide +kernel
theorem cuBAAA_0 : vectorT (get true) 0 [.B,.A,.A,.A] = rd uBAAA_0 := extend .B expRB cuAAA_0 _ huBAAA_0
theorem huBAAB_0 : ok (step rRB uAAB_0) uBAAB_0 = true := by decide +kernel
theorem cuBAAB_0 : vectorT (get true) 0 [.B,.A,.A,.B] = rd uBAAB_0 := extend .B expRB cuAAB_0 _ huBAAB_0
theorem huBAAC_0 : ok (step rRB uAAC_0) uBAAC_0 = true := by decide +kernel
theorem cuBAAC_0 : vectorT (get true) 0 [.B,.A,.A,.C] = rd uBAAC_0 := extend .B expRB cuAAC_0 _ huBAAC_0
theorem huBABA_0 : ok (step rRB uABA_0) uBABA_0 = true := by decide +kernel
theorem cuBABA_0 : vectorT (get true) 0 [.B,.A,.B,.A] = rd uBABA_0 := extend .B expRB cuABA_0 _ huBABA_0
theorem huBABB_0 : ok (step rRB uABB_0) uBABB_0 = true := by decide +kernel
theorem cuBABB_0 : vectorT (get true) 0 [.B,.A,.B,.B] = rd uBABB_0 := extend .B expRB cuABB_0 _ huBABB_0
theorem huBABC_0 : ok (step rRB uABC_0) uBABC_0 = true := by decide +kernel
theorem cuBABC_0 : vectorT (get true) 0 [.B,.A,.B,.C] = rd uBABC_0 := extend .B expRB cuABC_0 _ huBABC_0
theorem huBACA_0 : ok (step rRB uACA_0) uBACA_0 = true := by decide +kernel
theorem cuBACA_0 : vectorT (get true) 0 [.B,.A,.C,.A] = rd uBACA_0 := extend .B expRB cuACA_0 _ huBACA_0
theorem huBACB_0 : ok (step rRB uACB_0) uBACB_0 = true := by decide +kernel
theorem cuBACB_0 : vectorT (get true) 0 [.B,.A,.C,.B] = rd uBACB_0 := extend .B expRB cuACB_0 _ huBACB_0
theorem huBBAA_0 : ok (step rRB uBAA_0) uBBAA_0 = true := by decide +kernel
theorem cuBBAA_0 : vectorT (get true) 0 [.B,.B,.A,.A] = rd uBBAA_0 := extend .B expRB cuBAA_0 _ huBBAA_0
theorem huBBAB_0 : ok (step rRB uBAB_0) uBBAB_0 = true := by decide +kernel
theorem cuBBAB_0 : vectorT (get true) 0 [.B,.B,.A,.B] = rd uBBAB_0 := extend .B expRB cuBAB_0 _ huBBAB_0
theorem huBBAC_0 : ok (step rRB uBAC_0) uBBAC_0 = true := by decide +kernel
theorem cuBBAC_0 : vectorT (get true) 0 [.B,.B,.A,.C] = rd uBBAC_0 := extend .B expRB cuBAC_0 _ huBBAC_0
theorem huBBBA_0 : ok (step rRB uBBA_0) uBBBA_0 = true := by decide +kernel
theorem cuBBBA_0 : vectorT (get true) 0 [.B,.B,.B,.A] = rd uBBBA_0 := extend .B expRB cuBBA_0 _ huBBBA_0
theorem huBBBB_0 : ok (step rRB uBBB_0) uBBBB_0 = true := by decide +kernel
theorem cuBBBB_0 : vectorT (get true) 0 [.B,.B,.B,.B] = rd uBBBB_0 := extend .B expRB cuBBB_0 _ huBBBB_0
theorem huBBBC_0 : ok (step rRB uBBC_0) uBBBC_0 = true := by decide +kernel
theorem cuBBBC_0 : vectorT (get true) 0 [.B,.B,.B,.C] = rd uBBBC_0 := extend .B expRB cuBBC_0 _ huBBBC_0
theorem huBBCA_0 : ok (step rRB uBCA_0) uBBCA_0 = true := by decide +kernel
theorem cuBBCA_0 : vectorT (get true) 0 [.B,.B,.C,.A] = rd uBBCA_0 := extend .B expRB cuBCA_0 _ huBBCA_0
theorem huBBCB_0 : ok (step rRB uBCB_0) uBBCB_0 = true := by decide +kernel
theorem cuBBCB_0 : vectorT (get true) 0 [.B,.B,.C,.B] = rd uBBCB_0 := extend .B expRB cuBCB_0 _ huBBCB_0
theorem huBCAA_0 : ok (step rRB uCAA_0) uBCAA_0 = true := by decide +kernel
theorem cuBCAA_0 : vectorT (get true) 0 [.B,.C,.A,.A] = rd uBCAA_0 := extend .B expRB cuCAA_0 _ huBCAA_0
theorem huBCAB_0 : ok (step rRB uCAB_0) uBCAB_0 = true := by decide +kernel
theorem cuBCAB_0 : vectorT (get true) 0 [.B,.C,.A,.B] = rd uBCAB_0 := extend .B expRB cuCAB_0 _ huBCAB_0
theorem huBCBA_0 : ok (step rRB uCBA_0) uBCBA_0 = true := by decide +kernel
theorem cuBCBA_0 : vectorT (get true) 0 [.B,.C,.B,.A] = rd uBCBA_0 := extend .B expRB cuCBA_0 _ huBCBA_0
theorem huBCBB_0 : ok (step rRB uCBB_0) uBCBB_0 = true := by decide +kernel
theorem cuBCBB_0 : vectorT (get true) 0 [.B,.C,.B,.B] = rd uBCBB_0 := extend .B expRB cuCBB_0 _ huBCBB_0
theorem huCAAA_0 : ok (step rRC uAAA_0) uCAAA_0 = true := by decide +kernel
theorem cuCAAA_0 : vectorT (get true) 0 [.C,.A,.A,.A] = rd uCAAA_0 := extend .C expRC cuAAA_0 _ huCAAA_0
theorem huCAAB_0 : ok (step rRC uAAB_0) uCAAB_0 = true := by decide +kernel
theorem cuCAAB_0 : vectorT (get true) 0 [.C,.A,.A,.B] = rd uCAAB_0 := extend .C expRC cuAAB_0 _ huCAAB_0
theorem huCABA_0 : ok (step rRC uABA_0) uCABA_0 = true := by decide +kernel
theorem cuCABA_0 : vectorT (get true) 0 [.C,.A,.B,.A] = rd uCABA_0 := extend .C expRC cuABA_0 _ huCABA_0
theorem huCABB_0 : ok (step rRC uABB_0) uCABB_0 = true := by decide +kernel
theorem cuCABB_0 : vectorT (get true) 0 [.C,.A,.B,.B] = rd uCABB_0 := extend .C expRC cuABB_0 _ huCABB_0
theorem huCBAA_0 : ok (step rRC uBAA_0) uCBAA_0 = true := by decide +kernel
theorem cuCBAA_0 : vectorT (get true) 0 [.C,.B,.A,.A] = rd uCBAA_0 := extend .C expRC cuBAA_0 _ huCBAA_0
theorem huCBAB_0 : ok (step rRC uBAB_0) uCBAB_0 = true := by decide +kernel
theorem cuCBAB_0 : vectorT (get true) 0 [.C,.B,.A,.B] = rd uCBAB_0 := extend .C expRC cuBAB_0 _ huCBAB_0
theorem huCBBA_0 : ok (step rRC uBBA_0) uCBBA_0 = true := by decide +kernel
theorem cuCBBA_0 : vectorT (get true) 0 [.C,.B,.B,.A] = rd uCBBA_0 := extend .C expRC cuBBA_0 _ huCBBA_0
theorem huCBBB_0 : ok (step rRC uBBB_0) uCBBB_0 = true := by decide +kernel
theorem cuCBBB_0 : vectorT (get true) 0 [.C,.B,.B,.B] = rd uCBBB_0 := extend .C expRC cuBBB_0 _ huCBBB_0
end Kinetic.Uniform.Grid.Fast.VI
