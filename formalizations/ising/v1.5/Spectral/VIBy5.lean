import VIProofRA
import VIProofRB
import VIProofRC
import VIEntries
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem cu_5 : vectorT (get true) 5 [] = rd u_5 := empty true 5
theorem huA_5 : ok (step rRA u_5) uA_5 = true := by decide +kernel
theorem cuA_5 : vectorT (get true) 5 [.A] = rd uA_5 := extend .A expRA cu_5 _ huA_5
theorem huB_5 : ok (step rRB u_5) uB_5 = true := by decide +kernel
theorem cuB_5 : vectorT (get true) 5 [.B] = rd uB_5 := extend .B expRB cu_5 _ huB_5
theorem huC_5 : ok (step rRC u_5) uC_5 = true := by decide +kernel
theorem cuC_5 : vectorT (get true) 5 [.C] = rd uC_5 := extend .C expRC cu_5 _ huC_5
theorem huAA_5 : ok (step rRA uA_5) uAA_5 = true := by decide +kernel
theorem cuAA_5 : vectorT (get true) 5 [.A,.A] = rd uAA_5 := extend .A expRA cuA_5 _ huAA_5
theorem huAB_5 : ok (step rRA uB_5) uAB_5 = true := by decide +kernel
theorem cuAB_5 : vectorT (get true) 5 [.A,.B] = rd uAB_5 := extend .A expRA cuB_5 _ huAB_5
theorem huAC_5 : ok (step rRA uC_5) uAC_5 = true := by decide +kernel
theorem cuAC_5 : vectorT (get true) 5 [.A,.C] = rd uAC_5 := extend .A expRA cuC_5 _ huAC_5
theorem huBA_5 : ok (step rRB uA_5) uBA_5 = true := by decide +kernel
theorem cuBA_5 : vectorT (get true) 5 [.B,.A] = rd uBA_5 := extend .B expRB cuA_5 _ huBA_5
theorem huBB_5 : ok (step rRB uB_5) uBB_5 = true := by decide +kernel
theorem cuBB_5 : vectorT (get true) 5 [.B,.B] = rd uBB_5 := extend .B expRB cuB_5 _ huBB_5
theorem huBC_5 : ok (step rRB uC_5) uBC_5 = true := by decide +kernel
theorem cuBC_5 : vectorT (get true) 5 [.B,.C] = rd uBC_5 := extend .B expRB cuC_5 _ huBC_5
theorem huCA_5 : ok (step rRC uA_5) uCA_5 = true := by decide +kernel
theorem cuCA_5 : vectorT (get true) 5 [.C,.A] = rd uCA_5 := extend .C expRC cuA_5 _ huCA_5
theorem huCB_5 : ok (step rRC uB_5) uCB_5 = true := by decide +kernel
theorem cuCB_5 : vectorT (get true) 5 [.C,.B] = rd uCB_5 := extend .C expRC cuB_5 _ huCB_5
theorem huAAA_5 : ok (step rRA uAA_5) uAAA_5 = true := by decide +kernel
theorem cuAAA_5 : vectorT (get true) 5 [.A,.A,.A] = rd uAAA_5 := extend .A expRA cuAA_5 _ huAAA_5
theorem huAAB_5 : ok (step rRA uAB_5) uAAB_5 = true := by decide +kernel
theorem cuAAB_5 : vectorT (get true) 5 [.A,.A,.B] = rd uAAB_5 := extend .A expRA cuAB_5 _ huAAB_5
theorem huAAC_5 : ok (step rRA uAC_5) uAAC_5 = true := by decide +kernel
theorem cuAAC_5 : vectorT (get true) 5 [.A,.A,.C] = rd uAAC_5 := extend .A expRA cuAC_5 _ huAAC_5
theorem huABA_5 : ok (step rRA uBA_5) uABA_5 = true := by decide +kernel
theorem cuABA_5 : vectorT (get true) 5 [.A,.B,.A] = rd uABA_5 := extend .A expRA cuBA_5 _ huABA_5
theorem huABB_5 : ok (step rRA uBB_5) uABB_5 = true := by decide +kernel
theorem cuABB_5 : vectorT (get true) 5 [.A,.B,.B] = rd uABB_5 := extend .A expRA cuBB_5 _ huABB_5
theorem huABC_5 : ok (step rRA uBC_5) uABC_5 = true := by decide +kernel
theorem cuABC_5 : vectorT (get true) 5 [.A,.B,.C] = rd uABC_5 := extend .A expRA cuBC_5 _ huABC_5
theorem huACA_5 : ok (step rRA uCA_5) uACA_5 = true := by decide +kernel
theorem cuACA_5 : vectorT (get true) 5 [.A,.C,.A] = rd uACA_5 := extend .A expRA cuCA_5 _ huACA_5
theorem huACB_5 : ok (step rRA uCB_5) uACB_5 = true := by decide +kernel
theorem cuACB_5 : vectorT (get true) 5 [.A,.C,.B] = rd uACB_5 := extend .A expRA cuCB_5 _ huACB_5
theorem huBAA_5 : ok (step rRB uAA_5) uBAA_5 = true := by decide +kernel
theorem cuBAA_5 : vectorT (get true) 5 [.B,.A,.A] = rd uBAA_5 := extend .B expRB cuAA_5 _ huBAA_5
theorem huBAB_5 : ok (step rRB uAB_5) uBAB_5 = true := by decide +kernel
theorem cuBAB_5 : vectorT (get true) 5 [.B,.A,.B] = rd uBAB_5 := extend .B expRB cuAB_5 _ huBAB_5
theorem huBAC_5 : ok (step rRB uAC_5) uBAC_5 = true := by decide +kernel
theorem cuBAC_5 : vectorT (get true) 5 [.B,.A,.C] = rd uBAC_5 := extend .B expRB cuAC_5 _ huBAC_5
theorem huBBA_5 : ok (step rRB uBA_5) uBBA_5 = true := by decide +kernel
theorem cuBBA_5 : vectorT (get true) 5 [.B,.B,.A] = rd uBBA_5 := extend .B expRB cuBA_5 _ huBBA_5
theorem huBBB_5 : ok (step rRB uBB_5) uBBB_5 = true := by decide +kernel
theorem cuBBB_5 : vectorT (get true) 5 [.B,.B,.B] = rd uBBB_5 := extend .B expRB cuBB_5 _ huBBB_5
theorem huBBC_5 : ok (step rRB uBC_5) uBBC_5 = true := by decide +kernel
theorem cuBBC_5 : vectorT (get true) 5 [.B,.B,.C] = rd uBBC_5 := extend .B expRB cuBC_5 _ huBBC_5
theorem huBCA_5 : ok (step rRB uCA_5) uBCA_5 = true := by decide +kernel
theorem cuBCA_5 : vectorT (get true) 5 [.B,.C,.A] = rd uBCA_5 := extend .B expRB cuCA_5 _ huBCA_5
theorem huBCB_5 : ok (step rRB uCB_5) uBCB_5 = true := by decide +kernel
theorem cuBCB_5 : vectorT (get true) 5 [.B,.C,.B] = rd uBCB_5 := extend .B expRB cuCB_5 _ huBCB_5
theorem huCAA_5 : ok (step rRC uAA_5) uCAA_5 = true := by decide +kernel
theorem cuCAA_5 : vectorT (get true) 5 [.C,.A,.A] = rd uCAA_5 := extend .C expRC cuAA_5 _ huCAA_5
theorem huCAB_5 : ok (step rRC uAB_5) uCAB_5 = true := by decide +kernel
theorem cuCAB_5 : vectorT (get true) 5 [.C,.A,.B] = rd uCAB_5 := extend .C expRC cuAB_5 _ huCAB_5
theorem huCBA_5 : ok (step rRC uBA_5) uCBA_5 = true := by decide +kernel
theorem cuCBA_5 : vectorT (get true) 5 [.C,.B,.A] = rd uCBA_5 := extend .C expRC cuBA_5 _ huCBA_5
theorem huCBB_5 : ok (step rRC uBB_5) uCBB_5 = true := by decide +kernel
theorem cuCBB_5 : vectorT (get true) 5 [.C,.B,.B] = rd uCBB_5 := extend .C expRC cuBB_5 _ huCBB_5
theorem huAAAA_5 : ok (step rRA uAAA_5) uAAAA_5 = true := by decide +kernel
theorem cuAAAA_5 : vectorT (get true) 5 [.A,.A,.A,.A] = rd uAAAA_5 := extend .A expRA cuAAA_5 _ huAAAA_5
theorem huAAAB_5 : ok (step rRA uAAB_5) uAAAB_5 = true := by decide +kernel
theorem cuAAAB_5 : vectorT (get true) 5 [.A,.A,.A,.B] = rd uAAAB_5 := extend .A expRA cuAAB_5 _ huAAAB_5
theorem huAAAC_5 : ok (step rRA uAAC_5) uAAAC_5 = true := by decide +kernel
theorem cuAAAC_5 : vectorT (get true) 5 [.A,.A,.A,.C] = rd uAAAC_5 := extend .A expRA cuAAC_5 _ huAAAC_5
theorem huAABA_5 : ok (step rRA uABA_5) uAABA_5 = true := by decide +kernel
theorem cuAABA_5 : vectorT (get true) 5 [.A,.A,.B,.A] = rd uAABA_5 := extend .A expRA cuABA_5 _ huAABA_5
theorem huAABB_5 : ok (step rRA uABB_5) uAABB_5 = true := by decide +kernel
theorem cuAABB_5 : vectorT (get true) 5 [.A,.A,.B,.B] = rd uAABB_5 := extend .A expRA cuABB_5 _ huAABB_5
theorem huAABC_5 : ok (step rRA uABC_5) uAABC_5 = true := by decide +kernel
theorem cuAABC_5 : vectorT (get true) 5 [.A,.A,.B,.C] = rd uAABC_5 := extend .A expRA cuABC_5 _ huAABC_5
theorem huAACA_5 : ok (step rRA uACA_5) uAACA_5 = true := by decide +kernel
theorem cuAACA_5 : vectorT (get true) 5 [.A,.A,.C,.A] = rd uAACA_5 := extend .A expRA cuACA_5 _ huAACA_5
theorem huAACB_5 : ok (step rRA uACB_5) uAACB_5 = true := by decide +kernel
theorem cuAACB_5 : vectorT (get true) 5 [.A,.A,.C,.B] = rd uAACB_5 := extend .A expRA cuACB_5 _ huAACB_5
theorem huABAA_5 : ok (step rRA uBAA_5) uABAA_5 = true := by decide +kernel
theorem cuABAA_5 : vectorT (get true) 5 [.A,.B,.A,.A] = rd uABAA_5 := extend .A expRA cuBAA_5 _ huABAA_5
theorem huABAB_5 : ok (step rRA uBAB_5) uABAB_5 = true := by decide +kernel
theorem cuABAB_5 : vectorT (get true) 5 [.A,.B,.A,.B] = rd uABAB_5 := extend .A expRA cuBAB_5 _ huABAB_5
theorem huABAC_5 : ok (step rRA uBAC_5) uABAC_5 = true := by decide +kernel
theorem cuABAC_5 : vectorT (get true) 5 [.A,.B,.A,.C] = rd uABAC_5 := extend .A expRA cuBAC_5 _ huABAC_5
theorem huABBA_5 : ok (step rRA uBBA_5) uABBA_5 = true := by decide +kernel
theorem cuABBA_5 : vectorT (get true) 5 [.A,.B,.B,.A] = rd uABBA_5 := extend .A expRA cuBBA_5 _ huABBA_5
theorem huABBB_5 : ok (step rRA uBBB_5) uABBB_5 = true := by decide +kernel
theorem cuABBB_5 : vectorT (get true) 5 [.A,.B,.B,.B] = rd uABBB_5 := extend .A expRA cuBBB_5 _ huABBB_5
theorem huABBC_5 : ok (step rRA uBBC_5) uABBC_5 = true := by decide +kernel
theorem cuABBC_5 : vectorT (get true) 5 [.A,.B,.B,.C] = rd uABBC_5 := extend .A expRA cuBBC_5 _ huABBC_5
theorem huABCA_5 : ok (step rRA uBCA_5) uABCA_5 = true := by decide +kernel
theorem cuABCA_5 : vectorT (get true) 5 [.A,.B,.C,.A] = rd uABCA_5 := extend .A expRA cuBCA_5 _ huABCA_5
theorem huABCB_5 : ok (step rRA uBCB_5) uABCB_5 = true := by decide +kernel
theorem cuABCB_5 : vectorT (get true) 5 [.A,.B,.C,.B] = rd uABCB_5 := extend .A expRA cuBCB_5 _ huABCB_5
theorem huACAA_5 : ok (step rRA uCAA_5) uACAA_5 = true := by decide +kernel
theorem cuACAA_5 : vectorT (get true) 5 [.A,.C,.A,.A] = rd uACAA_5 := extend .A expRA cuCAA_5 _ huACAA_5
theorem huACAB_5 : ok (step rRA uCAB_5) uACAB_5 = true := by decide +kernel
theorem cuACAB_5 : vectorT (get true) 5 [.A,.C,.A,.B] = rd uACAB_5 := extend .A expRA cuCAB_5 _ huACAB_5
theorem huACBA_5 : ok (step rRA uCBA_5) uACBA_5 = true := by decide +kernel
theorem cuACBA_5 : vectorT (get true) 5 [.A,.C,.B,.A] = rd uACBA_5 := extend .A expRA cuCBA_5 _ huACBA_5
theorem huACBB_5 : ok (step rRA uCBB_5) uACBB_5 = true := by decide +kernel
theorem cuACBB_5 : vectorT (get true) 5 [.A,.C,.B,.B] = rd uACBB_5 := extend .A expRA cuCBB_5 _ huACBB_5
theorem huBAAA_5 : ok (step rRB uAAA_5) uBAAA_5 = true := by decide +kernel
theorem cuBAAA_5 : vectorT (get true) 5 [.B,.A,.A,.A] = rd uBAAA_5 := extend .B expRB cuAAA_5 _ huBAAA_5
theorem huBAAB_5 : ok (step rRB uAAB_5) uBAAB_5 = true := by decide +kernel
theorem cuBAAB_5 : vectorT (get true) 5 [.B,.A,.A,.B] = rd uBAAB_5 := extend .B expRB cuAAB_5 _ huBAAB_5
theorem huBAAC_5 : ok (step rRB uAAC_5) uBAAC_5 = true := by decide +kernel
theorem cuBAAC_5 : vectorT (get true) 5 [.B,.A,.A,.C] = rd uBAAC_5 := extend .B expRB cuAAC_5 _ huBAAC_5
theorem huBABA_5 : ok (step rRB uABA_5) uBABA_5 = true := by decide +kernel
theorem cuBABA_5 : vectorT (get true) 5 [.B,.A,.B,.A] = rd uBABA_5 := extend .B expRB cuABA_5 _ huBABA_5
theorem huBABB_5 : ok (step rRB uABB_5) uBABB_5 = true := by decide +kernel
theorem cuBABB_5 : vectorT (get true) 5 [.B,.A,.B,.B] = rd uBABB_5 := extend .B expRB cuABB_5 _ huBABB_5
theorem huBABC_5 : ok (step rRB uABC_5) uBABC_5 = true := by decide +kernel
theorem cuBABC_5 : vectorT (get true) 5 [.B,.A,.B,.C] = rd uBABC_5 := extend .B expRB cuABC_5 _ huBABC_5
theorem huBACA_5 : ok (step rRB uACA_5) uBACA_5 = true := by decide +kernel
theorem cuBACA_5 : vectorT (get true) 5 [.B,.A,.C,.A] = rd uBACA_5 := extend .B expRB cuACA_5 _ huBACA_5
theorem huBACB_5 : ok (step rRB uACB_5) uBACB_5 = true := by decide +kernel
theorem cuBACB_5 : vectorT (get true) 5 [.B,.A,.C,.B] = rd uBACB_5 := extend .B expRB cuACB_5 _ huBACB_5
theorem huBBAA_5 : ok (step rRB uBAA_5) uBBAA_5 = true := by decide +kernel
theorem cuBBAA_5 : vectorT (get true) 5 [.B,.B,.A,.A] = rd uBBAA_5 := extend .B expRB cuBAA_5 _ huBBAA_5
theorem huBBAB_5 : ok (step rRB uBAB_5) uBBAB_5 = true := by decide +kernel
theorem cuBBAB_5 : vectorT (get true) 5 [.B,.B,.A,.B] = rd uBBAB_5 := extend .B expRB cuBAB_5 _ huBBAB_5
theorem huBBAC_5 : ok (step rRB uBAC_5) uBBAC_5 = true := by decide +kernel
theorem cuBBAC_5 : vectorT (get true) 5 [.B,.B,.A,.C] = rd uBBAC_5 := extend .B expRB cuBAC_5 _ huBBAC_5
theorem huBBBA_5 : ok (step rRB uBBA_5) uBBBA_5 = true := by decide +kernel
theorem cuBBBA_5 : vectorT (get true) 5 [.B,.B,.B,.A] = rd uBBBA_5 := extend .B expRB cuBBA_5 _ huBBBA_5
theorem huBBBB_5 : ok (step rRB uBBB_5) uBBBB_5 = true := by decide +kernel
theorem cuBBBB_5 : vectorT (get true) 5 [.B,.B,.B,.B] = rd uBBBB_5 := extend .B expRB cuBBB_5 _ huBBBB_5
theorem huBBBC_5 : ok (step rRB uBBC_5) uBBBC_5 = true := by decide +kernel
theorem cuBBBC_5 : vectorT (get true) 5 [.B,.B,.B,.C] = rd uBBBC_5 := extend .B expRB cuBBC_5 _ huBBBC_5
theorem huBBCA_5 : ok (step rRB uBCA_5) uBBCA_5 = true := by decide +kernel
theorem cuBBCA_5 : vectorT (get true) 5 [.B,.B,.C,.A] = rd uBBCA_5 := extend .B expRB cuBCA_5 _ huBBCA_5
theorem huBBCB_5 : ok (step rRB uBCB_5) uBBCB_5 = true := by decide +kernel
theorem cuBBCB_5 : vectorT (get true) 5 [.B,.B,.C,.B] = rd uBBCB_5 := extend .B expRB cuBCB_5 _ huBBCB_5
theorem huBCAA_5 : ok (step rRB uCAA_5) uBCAA_5 = true := by decide +kernel
theorem cuBCAA_5 : vectorT (get true) 5 [.B,.C,.A,.A] = rd uBCAA_5 := extend .B expRB cuCAA_5 _ huBCAA_5
theorem huBCAB_5 : ok (step rRB uCAB_5) uBCAB_5 = true := by decide +kernel
theorem cuBCAB_5 : vectorT (get true) 5 [.B,.C,.A,.B] = rd uBCAB_5 := extend .B expRB cuCAB_5 _ huBCAB_5
theorem huBCBA_5 : ok (step rRB uCBA_5) uBCBA_5 = true := by decide +kernel
theorem cuBCBA_5 : vectorT (get true) 5 [.B,.C,.B,.A] = rd uBCBA_5 := extend .B expRB cuCBA_5 _ huBCBA_5
theorem huBCBB_5 : ok (step rRB uCBB_5) uBCBB_5 = true := by decide +kernel
theorem cuBCBB_5 : vectorT (get true) 5 [.B,.C,.B,.B] = rd uBCBB_5 := extend .B expRB cuCBB_5 _ huBCBB_5
theorem huCAAA_5 : ok (step rRC uAAA_5) uCAAA_5 = true := by decide +kernel
theorem cuCAAA_5 : vectorT (get true) 5 [.C,.A,.A,.A] = rd uCAAA_5 := extend .C expRC cuAAA_5 _ huCAAA_5
theorem huCAAB_5 : ok (step rRC uAAB_5) uCAAB_5 = true := by decide +kernel
theorem cuCAAB_5 : vectorT (get true) 5 [.C,.A,.A,.B] = rd uCAAB_5 := extend .C expRC cuAAB_5 _ huCAAB_5
theorem huCABA_5 : ok (step rRC uABA_5) uCABA_5 = true := by decide +kernel
theorem cuCABA_5 : vectorT (get true) 5 [.C,.A,.B,.A] = rd uCABA_5 := extend .C expRC cuABA_5 _ huCABA_5
theorem huCABB_5 : ok (step rRC uABB_5) uCABB_5 = true := by decide +kernel
theorem cuCABB_5 : vectorT (get true) 5 [.C,.A,.B,.B] = rd uCABB_5 := extend .C expRC cuABB_5 _ huCABB_5
theorem huCBAA_5 : ok (step rRC uBAA_5) uCBAA_5 = true := by decide +kernel
theorem cuCBAA_5 : vectorT (get true) 5 [.C,.B,.A,.A] = rd uCBAA_5 := extend .C expRC cuBAA_5 _ huCBAA_5
theorem huCBAB_5 : ok (step rRC uBAB_5) uCBAB_5 = true := by decide +kernel
theorem cuCBAB_5 : vectorT (get true) 5 [.C,.B,.A,.B] = rd uCBAB_5 := extend .C expRC cuBAB_5 _ huCBAB_5
theorem huCBBA_5 : ok (step rRC uBBA_5) uCBBA_5 = true := by decide +kernel
theorem cuCBBA_5 : vectorT (get true) 5 [.C,.B,.B,.A] = rd uCBBA_5 := extend .C expRC cuBBA_5 _ huCBBA_5
theorem huCBBB_5 : ok (step rRC uBBB_5) uCBBB_5 = true := by decide +kernel
theorem cuCBBB_5 : vectorT (get true) 5 [.C,.B,.B,.B] = rd uCBBB_5 := extend .C expRC cuBBB_5 _ huCBBB_5
end Kinetic.Uniform.Grid.Fast.VI
