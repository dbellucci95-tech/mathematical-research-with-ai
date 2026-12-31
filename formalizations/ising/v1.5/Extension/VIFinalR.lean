import VIProofRA
import VIProofRB
import VIProofRC
import VIVectorsR
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem cvR_0 : vectorT (get true) 0 [] = rd vR_0 := empty true 0
theorem cvR_1 : vectorT (get true) 1 [] = rd vR_1 := empty true 1
theorem cvR_2 : vectorT (get true) 2 [] = rd vR_2 := empty true 2
theorem cvR_3 : vectorT (get true) 3 [] = rd vR_3 := empty true 3
theorem cvR_4 : vectorT (get true) 4 [] = rd vR_4 := empty true 4
theorem cvR_5 : vectorT (get true) 5 [] = rd vR_5 := empty true 5
theorem cvR_6 : vectorT (get true) 6 [] = rd vR_6 := empty true 6
theorem cvRA_0 : vectorT (get true) 0 [.A] = rd vRA_0 := extend .A expRA cvR_0 _ hvRA_0
theorem cvRA_1 : vectorT (get true) 1 [.A] = rd vRA_1 := extend .A expRA cvR_1 _ hvRA_1
theorem cvRA_2 : vectorT (get true) 2 [.A] = rd vRA_2 := extend .A expRA cvR_2 _ hvRA_2
theorem cvRA_3 : vectorT (get true) 3 [.A] = rd vRA_3 := extend .A expRA cvR_3 _ hvRA_3
theorem cvRA_4 : vectorT (get true) 4 [.A] = rd vRA_4 := extend .A expRA cvR_4 _ hvRA_4
theorem cvRA_5 : vectorT (get true) 5 [.A] = rd vRA_5 := extend .A expRA cvR_5 _ hvRA_5
theorem cvRA_6 : vectorT (get true) 6 [.A] = rd vRA_6 := extend .A expRA cvR_6 _ hvRA_6
theorem cvRB_0 : vectorT (get true) 0 [.B] = rd vRB_0 := extend .B expRB cvR_0 _ hvRB_0
theorem cvRB_1 : vectorT (get true) 1 [.B] = rd vRB_1 := extend .B expRB cvR_1 _ hvRB_1
theorem cvRB_2 : vectorT (get true) 2 [.B] = rd vRB_2 := extend .B expRB cvR_2 _ hvRB_2
theorem cvRB_3 : vectorT (get true) 3 [.B] = rd vRB_3 := extend .B expRB cvR_3 _ hvRB_3
theorem cvRB_4 : vectorT (get true) 4 [.B] = rd vRB_4 := extend .B expRB cvR_4 _ hvRB_4
theorem cvRB_5 : vectorT (get true) 5 [.B] = rd vRB_5 := extend .B expRB cvR_5 _ hvRB_5
theorem cvRB_6 : vectorT (get true) 6 [.B] = rd vRB_6 := extend .B expRB cvR_6 _ hvRB_6
theorem cvRC_0 : vectorT (get true) 0 [.C] = rd vRC_0 := extend .C expRC cvR_0 _ hvRC_0
theorem cvRC_1 : vectorT (get true) 1 [.C] = rd vRC_1 := extend .C expRC cvR_1 _ hvRC_1
theorem cvRC_2 : vectorT (get true) 2 [.C] = rd vRC_2 := extend .C expRC cvR_2 _ hvRC_2
theorem cvRC_3 : vectorT (get true) 3 [.C] = rd vRC_3 := extend .C expRC cvR_3 _ hvRC_3
theorem cvRC_4 : vectorT (get true) 4 [.C] = rd vRC_4 := extend .C expRC cvR_4 _ hvRC_4
theorem cvRC_5 : vectorT (get true) 5 [.C] = rd vRC_5 := extend .C expRC cvR_5 _ hvRC_5
theorem cvRC_6 : vectorT (get true) 6 [.C] = rd vRC_6 := extend .C expRC cvR_6 _ hvRC_6
theorem cvRAA_3 : vectorT (get true) 3 [.A,.A] = rd vRAA_3 := extend .A expRA cvRA_3 _ hvRAA_3
theorem cvRAB_1 : vectorT (get true) 1 [.A,.B] = rd vRAB_1 := extend .A expRA cvRB_1 _ hvRAB_1
theorem cvRAB_4 : vectorT (get true) 4 [.A,.B] = rd vRAB_4 := extend .A expRA cvRB_4 _ hvRAB_4
theorem cvRAB_5 : vectorT (get true) 5 [.A,.B] = rd vRAB_5 := extend .A expRA cvRB_5 _ hvRAB_5
theorem cvRAC_2 : vectorT (get true) 2 [.A,.C] = rd vRAC_2 := extend .A expRA cvRC_2 _ hvRAC_2
theorem cvRAC_3 : vectorT (get true) 3 [.A,.C] = rd vRAC_3 := extend .A expRA cvRC_3 _ hvRAC_3
theorem cvRAC_5 : vectorT (get true) 5 [.A,.C] = rd vRAC_5 := extend .A expRA cvRC_5 _ hvRAC_5
theorem cvRBA_1 : vectorT (get true) 1 [.B,.A] = rd vRBA_1 := extend .B expRB cvRA_1 _ hvRBA_1
theorem cvRBB_0 : vectorT (get true) 0 [.B,.B] = rd vRBB_0 := extend .B expRB cvRB_0 _ hvRBB_0
theorem cvRBB_1 : vectorT (get true) 1 [.B,.B] = rd vRBB_1 := extend .B expRB cvRB_1 _ hvRBB_1
theorem cvRBB_2 : vectorT (get true) 2 [.B,.B] = rd vRBB_2 := extend .B expRB cvRB_2 _ hvRBB_2
theorem cvRBB_3 : vectorT (get true) 3 [.B,.B] = rd vRBB_3 := extend .B expRB cvRB_3 _ hvRBB_3
theorem cvRBB_4 : vectorT (get true) 4 [.B,.B] = rd vRBB_4 := extend .B expRB cvRB_4 _ hvRBB_4
theorem cvRBB_5 : vectorT (get true) 5 [.B,.B] = rd vRBB_5 := extend .B expRB cvRB_5 _ hvRBB_5
theorem cvRBB_6 : vectorT (get true) 6 [.B,.B] = rd vRBB_6 := extend .B expRB cvRB_6 _ hvRBB_6
theorem cvRBC_2 : vectorT (get true) 2 [.B,.C] = rd vRBC_2 := extend .B expRB cvRC_2 _ hvRBC_2
theorem cvRBC_3 : vectorT (get true) 3 [.B,.C] = rd vRBC_3 := extend .B expRB cvRC_3 _ hvRBC_3
theorem cvRBC_4 : vectorT (get true) 4 [.B,.C] = rd vRBC_4 := extend .B expRB cvRC_4 _ hvRBC_4
theorem cvRCB_1 : vectorT (get true) 1 [.C,.B] = rd vRCB_1 := extend .C expRC cvRB_1 _ hvRCB_1
theorem cvRCB_2 : vectorT (get true) 2 [.C,.B] = rd vRCB_2 := extend .C expRC cvRB_2 _ hvRCB_2
theorem cvRCB_3 : vectorT (get true) 3 [.C,.B] = rd vRCB_3 := extend .C expRC cvRB_3 _ hvRCB_3
theorem cvRCB_4 : vectorT (get true) 4 [.C,.B] = rd vRCB_4 := extend .C expRC cvRB_4 _ hvRCB_4
theorem cvRCB_5 : vectorT (get true) 5 [.C,.B] = rd vRCB_5 := extend .C expRC cvRB_5 _ hvRCB_5
theorem cvRAAA_3 : vectorT (get true) 3 [.A,.A,.A] = rd vRAAA_3 := extend .A expRA cvRAA_3 _ hvRAAA_3
theorem cvRAAB_1 : vectorT (get true) 1 [.A,.A,.B] = rd vRAAB_1 := extend .A expRA cvRAB_1 _ hvRAAB_1
theorem cvRAAB_4 : vectorT (get true) 4 [.A,.A,.B] = rd vRAAB_4 := extend .A expRA cvRAB_4 _ hvRAAB_4
theorem cvRAAB_5 : vectorT (get true) 5 [.A,.A,.B] = rd vRAAB_5 := extend .A expRA cvRAB_5 _ hvRAAB_5
theorem cvRAAC_2 : vectorT (get true) 2 [.A,.A,.C] = rd vRAAC_2 := extend .A expRA cvRAC_2 _ hvRAAC_2
theorem cvRAAC_3 : vectorT (get true) 3 [.A,.A,.C] = rd vRAAC_3 := extend .A expRA cvRAC_3 _ hvRAAC_3
theorem cvRAAC_5 : vectorT (get true) 5 [.A,.A,.C] = rd vRAAC_5 := extend .A expRA cvRAC_5 _ hvRAAC_5
theorem cvRABB_2 : vectorT (get true) 2 [.A,.B,.B] = rd vRABB_2 := extend .A expRA cvRBB_2 _ hvRABB_2
theorem cvRABB_3 : vectorT (get true) 3 [.A,.B,.B] = rd vRABB_3 := extend .A expRA cvRBB_3 _ hvRABB_3
theorem cvRABB_4 : vectorT (get true) 4 [.A,.B,.B] = rd vRABB_4 := extend .A expRA cvRBB_4 _ hvRABB_4
theorem cvRBAA_3 : vectorT (get true) 3 [.B,.A,.A] = rd vRBAA_3 := extend .B expRB cvRAA_3 _ hvRBAA_3
theorem cvRBBB_0 : vectorT (get true) 0 [.B,.B,.B] = rd vRBBB_0 := extend .B expRB cvRBB_0 _ hvRBBB_0
theorem cvRBBB_1 : vectorT (get true) 1 [.B,.B,.B] = rd vRBBB_1 := extend .B expRB cvRBB_1 _ hvRBBB_1
theorem cvRBBB_2 : vectorT (get true) 2 [.B,.B,.B] = rd vRBBB_2 := extend .B expRB cvRBB_2 _ hvRBBB_2
theorem cvRBBB_3 : vectorT (get true) 3 [.B,.B,.B] = rd vRBBB_3 := extend .B expRB cvRBB_3 _ hvRBBB_3
theorem cvRBBB_4 : vectorT (get true) 4 [.B,.B,.B] = rd vRBBB_4 := extend .B expRB cvRBB_4 _ hvRBBB_4
theorem cvRBBB_6 : vectorT (get true) 6 [.B,.B,.B] = rd vRBBB_6 := extend .B expRB cvRBB_6 _ hvRBBB_6
theorem cvRBCB_1 : vectorT (get true) 1 [.B,.C,.B] = rd vRBCB_1 := extend .B expRB cvRCB_1 _ hvRBCB_1
theorem cvRBCB_2 : vectorT (get true) 2 [.B,.C,.B] = rd vRBCB_2 := extend .B expRB cvRCB_2 _ hvRBCB_2
theorem cvRBCB_3 : vectorT (get true) 3 [.B,.C,.B] = rd vRBCB_3 := extend .B expRB cvRCB_3 _ hvRBCB_3
theorem cvRBCB_5 : vectorT (get true) 5 [.B,.C,.B] = rd vRBCB_5 := extend .B expRB cvRCB_5 _ hvRBCB_5
theorem cvRAAAA_3 : vectorT (get true) 3 [.A,.A,.A,.A] = rd vRAAAA_3 := extend .A expRA cvRAAA_3 _ hvRAAAA_3
theorem cvRAAAC_3 : vectorT (get true) 3 [.A,.A,.A,.C] = rd vRAAAC_3 := extend .A expRA cvRAAC_3 _ hvRAAAC_3
theorem cvRAABB_3 : vectorT (get true) 3 [.A,.A,.B,.B] = rd vRAABB_3 := extend .A expRA cvRABB_3 _ hvRAABB_3
theorem cvRAABB_4 : vectorT (get true) 4 [.A,.A,.B,.B] = rd vRAABB_4 := extend .A expRA cvRABB_4 _ hvRAABB_4
theorem cvRABBB_1 : vectorT (get true) 1 [.A,.B,.B,.B] = rd vRABBB_1 := extend .A expRA cvRBBB_1 _ hvRABBB_1
theorem cvRBBBB_0 : vectorT (get true) 0 [.B,.B,.B,.B] = rd vRBBBB_0 := extend .B expRB cvRBBB_0 _ hvRBBBB_0
theorem cvRBBBB_2 : vectorT (get true) 2 [.B,.B,.B,.B] = rd vRBBBB_2 := extend .B expRB cvRBBB_2 _ hvRBBBB_2
theorem cvRBBBB_3 : vectorT (get true) 3 [.B,.B,.B,.B] = rd vRBBBB_3 := extend .B expRB cvRBBB_3 _ hvRBBBB_3
theorem cvRBBBB_4 : vectorT (get true) 4 [.B,.B,.B,.B] = rd vRBBBB_4 := extend .B expRB cvRBBB_4 _ hvRBBBB_4
theorem cvRBBBB_6 : vectorT (get true) 6 [.B,.B,.B,.B] = rd vRBBBB_6 := extend .B expRB cvRBBB_6 _ hvRBBBB_6
theorem cvRBBCB_2 : vectorT (get true) 2 [.B,.B,.C,.B] = rd vRBBCB_2 := extend .B expRB cvRBCB_2 _ hvRBBCB_2
theorem block14 : compact (get true) false 0 rows14 columns14 = true := by
  refine assemble _ _ _ _ _ vs14 ?_ pass14
  exact (.cons cvRA_0 .nil)
theorem block15 : compact (get true) false 1 rows15 columns15 = true := by
  refine assemble _ _ _ _ _ vs15 ?_ pass15
  exact (.cons cvRA_1 (.cons cvRBB_0 (.cons cvRB_1 (.cons cvRBBBB_3 .nil))))
theorem block16 : compact (get true) false 2 rows16 columns16 = true := by
  refine assemble _ _ _ _ _ vs16 ?_ pass16
  exact (.cons cvRA_2 (.cons cvRB_1 (.cons cvRB_3 (.cons cvRB_2 (.cons cvRBBB_3 (.cons cvRBBBB_0 (.cons cvRABB_2 (.cons cvRAAAA_3 (.cons cvRBBBB_4 .nil)))))))))
theorem block17 : compact (get true) false 3 rows17 columns17 = true := by
  refine assemble _ _ _ _ _ vs17 ?_ pass17
  exact (.cons cvRA_3 (.cons cvRB_4 (.cons cvRB_2 (.cons cvRB_3 (.cons cvRBBB_3 (.cons cvRBB_5 (.cons cvRBA_1 (.cons cvRABBB_1 (.cons cvRAAB_4 (.cons cvRBAA_3 (.cons cvRBBBB_2 (.cons cvRBBBB_6 .nil))))))))))))
theorem block18 : compact (get true) false 4 rows18 columns18 = true := by
  refine assemble _ _ _ _ _ vs18 ?_ pass18
  exact (.cons cvRA_4 (.cons cvRB_5 (.cons cvRB_3 (.cons cvRB_4 (.cons cvRBBB_3 (.cons cvRBBBB_6 (.cons cvRABB_4 (.cons cvRAAAA_3 (.cons cvRBBBB_2 .nil)))))))))
theorem block19 : compact (get true) false 5 rows19 columns19 = true := by
  refine assemble _ _ _ _ _ vs19 ?_ pass19
  exact (.cons cvRA_5 (.cons cvRBB_6 (.cons cvRB_5 (.cons cvRBBBB_3 .nil))))
theorem block20 : compact (get true) false 6 rows20 columns20 = true := by
  refine assemble _ _ _ _ _ vs20 ?_ pass20
  exact (.cons cvRA_6 .nil)
theorem block21 : compact (get true) true 0 rows21 columns21 = true := by
  refine assemble _ _ _ _ _ vs21 ?_ pass21
  exact (.cons cvRA_0 .nil)
theorem block22 : compact (get true) true 1 rows22 columns22 = true := by
  refine assemble _ _ _ _ _ vs22 ?_ pass22
  exact (.cons cvRA_1 (.cons cvRBB_0 (.cons cvRC_0 (.cons cvRB_1 (.cons cvRC_1 (.cons cvRBBBB_3 .nil))))))
theorem block23 : compact (get true) true 2 rows23 columns23 = true := by
  refine assemble _ _ _ _ _ vs23 ?_ pass23
  exact (.cons cvRA_2 (.cons cvRB_1 (.cons cvRC_1 (.cons cvRC_3 (.cons cvRB_3 (.cons cvRCB_2 (.cons cvRBCB_1 (.cons cvRC_2 (.cons cvRCB_3 (.cons cvRBC_3 (.cons cvRAABB_3 (.cons cvRAAAC_3 (.cons cvRBBBB_2 (.cons cvRAAC_2 (.cons cvRAAB_1 .nil)))))))))))))))
theorem block24 : compact (get true) true 3 rows24 columns24 = true := by
  refine assemble _ _ _ _ _ vs24 ?_ pass24
  exact (.cons cvRA_3 (.cons cvRB_4 (.cons cvRC_4 (.cons cvRC_2 (.cons cvRB_2 (.cons cvRCB_3 (.cons cvRCB_5 (.cons cvRCB_1 (.cons cvRBC_4 (.cons cvRBC_2 (.cons cvRBB_1 (.cons cvRCB_2 (.cons cvRAAAA_3 (.cons cvRCB_4 (.cons cvRBCB_3 (.cons cvRAABB_3 (.cons cvRAABB_4 (.cons cvRAAC_5 (.cons cvRBBCB_2 (.cons cvRBBBB_2 .nil))))))))))))))))))))
theorem block25 : compact (get true) true 4 rows25 columns25 = true := by
  refine assemble _ _ _ _ _ vs25 ?_ pass25
  exact (.cons cvRA_4 (.cons cvRB_5 (.cons cvRC_5 (.cons cvRC_3 (.cons cvRB_3 (.cons cvRBC_4 (.cons cvRBCB_5 (.cons cvRC_4 (.cons cvRCB_3 (.cons cvRBC_3 (.cons cvRAABB_3 (.cons cvRAAAC_3 (.cons cvRBBBB_4 (.cons cvRBBCB_2 (.cons cvRAAB_5 .nil)))))))))))))))
theorem block26 : compact (get true) true 5 rows26 columns26 = true := by
  refine assemble _ _ _ _ _ vs26 ?_ pass26
  exact (.cons cvRA_5 (.cons cvRBB_6 (.cons cvRC_6 (.cons cvRB_5 (.cons cvRC_5 (.cons cvRBBBB_3 .nil))))))
theorem block27 : compact (get true) true 6 rows27 columns27 = true := by
  refine assemble _ _ _ _ _ vs27 ?_ pass27
  exact (.cons cvRA_6 .nil)
theorem complete2 : batch2 (get true) = true := by
  simp only [batch2,block14,block15,block16,block17,block18,block19,block20,Bool.and_true]
theorem complete3 : batch3 (get true) = true := by
  simp only [batch3,block21,block22,block23,block24,block25,block26,block27,Bool.and_true]
theorem checkedR : checked true = true := by
  rw [checked_eq]
  simp only [test,Bool.false_eq_true,if_false,if_true,complete2,complete3,Bool.and_true]
end Kinetic.Uniform.Grid.Fast.VI
