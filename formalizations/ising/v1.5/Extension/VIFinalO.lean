import VIProofOA
import VIProofOB
import VIProofOC
import VIVectorsO
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem cvO_0 : vectorT (get false) 0 [] = rd vO_0 := empty false 0
theorem cvO_1 : vectorT (get false) 1 [] = rd vO_1 := empty false 1
theorem cvO_2 : vectorT (get false) 2 [] = rd vO_2 := empty false 2
theorem cvO_3 : vectorT (get false) 3 [] = rd vO_3 := empty false 3
theorem cvO_4 : vectorT (get false) 4 [] = rd vO_4 := empty false 4
theorem cvO_5 : vectorT (get false) 5 [] = rd vO_5 := empty false 5
theorem cvO_6 : vectorT (get false) 6 [] = rd vO_6 := empty false 6
theorem cvOA_0 : vectorT (get false) 0 [.A] = rd vOA_0 := extend .A expOA cvO_0 _ hvOA_0
theorem cvOA_1 : vectorT (get false) 1 [.A] = rd vOA_1 := extend .A expOA cvO_1 _ hvOA_1
theorem cvOA_2 : vectorT (get false) 2 [.A] = rd vOA_2 := extend .A expOA cvO_2 _ hvOA_2
theorem cvOA_3 : vectorT (get false) 3 [.A] = rd vOA_3 := extend .A expOA cvO_3 _ hvOA_3
theorem cvOA_4 : vectorT (get false) 4 [.A] = rd vOA_4 := extend .A expOA cvO_4 _ hvOA_4
theorem cvOA_5 : vectorT (get false) 5 [.A] = rd vOA_5 := extend .A expOA cvO_5 _ hvOA_5
theorem cvOA_6 : vectorT (get false) 6 [.A] = rd vOA_6 := extend .A expOA cvO_6 _ hvOA_6
theorem cvOB_0 : vectorT (get false) 0 [.B] = rd vOB_0 := extend .B expOB cvO_0 _ hvOB_0
theorem cvOB_1 : vectorT (get false) 1 [.B] = rd vOB_1 := extend .B expOB cvO_1 _ hvOB_1
theorem cvOB_2 : vectorT (get false) 2 [.B] = rd vOB_2 := extend .B expOB cvO_2 _ hvOB_2
theorem cvOB_3 : vectorT (get false) 3 [.B] = rd vOB_3 := extend .B expOB cvO_3 _ hvOB_3
theorem cvOB_4 : vectorT (get false) 4 [.B] = rd vOB_4 := extend .B expOB cvO_4 _ hvOB_4
theorem cvOB_5 : vectorT (get false) 5 [.B] = rd vOB_5 := extend .B expOB cvO_5 _ hvOB_5
theorem cvOB_6 : vectorT (get false) 6 [.B] = rd vOB_6 := extend .B expOB cvO_6 _ hvOB_6
theorem cvOC_0 : vectorT (get false) 0 [.C] = rd vOC_0 := extend .C expOC cvO_0 _ hvOC_0
theorem cvOC_1 : vectorT (get false) 1 [.C] = rd vOC_1 := extend .C expOC cvO_1 _ hvOC_1
theorem cvOC_2 : vectorT (get false) 2 [.C] = rd vOC_2 := extend .C expOC cvO_2 _ hvOC_2
theorem cvOC_3 : vectorT (get false) 3 [.C] = rd vOC_3 := extend .C expOC cvO_3 _ hvOC_3
theorem cvOC_4 : vectorT (get false) 4 [.C] = rd vOC_4 := extend .C expOC cvO_4 _ hvOC_4
theorem cvOC_5 : vectorT (get false) 5 [.C] = rd vOC_5 := extend .C expOC cvO_5 _ hvOC_5
theorem cvOC_6 : vectorT (get false) 6 [.C] = rd vOC_6 := extend .C expOC cvO_6 _ hvOC_6
theorem cvOAA_3 : vectorT (get false) 3 [.A,.A] = rd vOAA_3 := extend .A expOA cvOA_3 _ hvOAA_3
theorem cvOAA_4 : vectorT (get false) 4 [.A,.A] = rd vOAA_4 := extend .A expOA cvOA_4 _ hvOAA_4
theorem cvOAC_3 : vectorT (get false) 3 [.A,.C] = rd vOAC_3 := extend .A expOA cvOC_3 _ hvOAC_3
theorem cvOAC_5 : vectorT (get false) 5 [.A,.C] = rd vOAC_5 := extend .A expOA cvOC_5 _ hvOAC_5
theorem cvOBB_0 : vectorT (get false) 0 [.B,.B] = rd vOBB_0 := extend .B expOB cvOB_0 _ hvOBB_0
theorem cvOBB_1 : vectorT (get false) 1 [.B,.B] = rd vOBB_1 := extend .B expOB cvOB_1 _ hvOBB_1
theorem cvOBB_2 : vectorT (get false) 2 [.B,.B] = rd vOBB_2 := extend .B expOB cvOB_2 _ hvOBB_2
theorem cvOBB_3 : vectorT (get false) 3 [.B,.B] = rd vOBB_3 := extend .B expOB cvOB_3 _ hvOBB_3
theorem cvOBB_4 : vectorT (get false) 4 [.B,.B] = rd vOBB_4 := extend .B expOB cvOB_4 _ hvOBB_4
theorem cvOBB_5 : vectorT (get false) 5 [.B,.B] = rd vOBB_5 := extend .B expOB cvOB_5 _ hvOBB_5
theorem cvOBB_6 : vectorT (get false) 6 [.B,.B] = rd vOBB_6 := extend .B expOB cvOB_6 _ hvOBB_6
theorem cvOBC_2 : vectorT (get false) 2 [.B,.C] = rd vOBC_2 := extend .B expOB cvOC_2 _ hvOBC_2
theorem cvOBC_3 : vectorT (get false) 3 [.B,.C] = rd vOBC_3 := extend .B expOB cvOC_3 _ hvOBC_3
theorem cvOBC_4 : vectorT (get false) 4 [.B,.C] = rd vOBC_4 := extend .B expOB cvOC_4 _ hvOBC_4
theorem cvOCB_0 : vectorT (get false) 0 [.C,.B] = rd vOCB_0 := extend .C expOC cvOB_0 _ hvOCB_0
theorem cvOCB_1 : vectorT (get false) 1 [.C,.B] = rd vOCB_1 := extend .C expOC cvOB_1 _ hvOCB_1
theorem cvOCB_2 : vectorT (get false) 2 [.C,.B] = rd vOCB_2 := extend .C expOC cvOB_2 _ hvOCB_2
theorem cvOCB_3 : vectorT (get false) 3 [.C,.B] = rd vOCB_3 := extend .C expOC cvOB_3 _ hvOCB_3
theorem cvOCB_4 : vectorT (get false) 4 [.C,.B] = rd vOCB_4 := extend .C expOC cvOB_4 _ hvOCB_4
theorem cvOCB_5 : vectorT (get false) 5 [.C,.B] = rd vOCB_5 := extend .C expOC cvOB_5 _ hvOCB_5
theorem cvOCB_6 : vectorT (get false) 6 [.C,.B] = rd vOCB_6 := extend .C expOC cvOB_6 _ hvOCB_6
theorem cvOAAA_3 : vectorT (get false) 3 [.A,.A,.A] = rd vOAAA_3 := extend .A expOA cvOAA_3 _ hvOAAA_3
theorem cvOAAA_4 : vectorT (get false) 4 [.A,.A,.A] = rd vOAAA_4 := extend .A expOA cvOAA_4 _ hvOAAA_4
theorem cvOAAC_3 : vectorT (get false) 3 [.A,.A,.C] = rd vOAAC_3 := extend .A expOA cvOAC_3 _ hvOAAC_3
theorem cvOAAC_5 : vectorT (get false) 5 [.A,.A,.C] = rd vOAAC_5 := extend .A expOA cvOAC_5 _ hvOAAC_5
theorem cvOABB_2 : vectorT (get false) 2 [.A,.B,.B] = rd vOABB_2 := extend .A expOA cvOBB_2 _ hvOABB_2
theorem cvOABB_3 : vectorT (get false) 3 [.A,.B,.B] = rd vOABB_3 := extend .A expOA cvOBB_3 _ hvOABB_3
theorem cvOABB_4 : vectorT (get false) 4 [.A,.B,.B] = rd vOABB_4 := extend .A expOA cvOBB_4 _ hvOABB_4
theorem cvOBAA_3 : vectorT (get false) 3 [.B,.A,.A] = rd vOBAA_3 := extend .B expOB cvOAA_3 _ hvOBAA_3
theorem cvOBAA_4 : vectorT (get false) 4 [.B,.A,.A] = rd vOBAA_4 := extend .B expOB cvOAA_4 _ hvOBAA_4
theorem cvOBBB_0 : vectorT (get false) 0 [.B,.B,.B] = rd vOBBB_0 := extend .B expOB cvOBB_0 _ hvOBBB_0
theorem cvOBBB_2 : vectorT (get false) 2 [.B,.B,.B] = rd vOBBB_2 := extend .B expOB cvOBB_2 _ hvOBBB_2
theorem cvOBBB_3 : vectorT (get false) 3 [.B,.B,.B] = rd vOBBB_3 := extend .B expOB cvOBB_3 _ hvOBBB_3
theorem cvOBBB_4 : vectorT (get false) 4 [.B,.B,.B] = rd vOBBB_4 := extend .B expOB cvOBB_4 _ hvOBBB_4
theorem cvOBCB_0 : vectorT (get false) 0 [.B,.C,.B] = rd vOBCB_0 := extend .B expOB cvOCB_0 _ hvOBCB_0
theorem cvOBCB_3 : vectorT (get false) 3 [.B,.C,.B] = rd vOBCB_3 := extend .B expOB cvOCB_3 _ hvOBCB_3
theorem cvOBCB_4 : vectorT (get false) 4 [.B,.C,.B] = rd vOBCB_4 := extend .B expOB cvOCB_4 _ hvOBCB_4
theorem cvOBCB_5 : vectorT (get false) 5 [.B,.C,.B] = rd vOBCB_5 := extend .B expOB cvOCB_5 _ hvOBCB_5
theorem cvOBCB_6 : vectorT (get false) 6 [.B,.C,.B] = rd vOBCB_6 := extend .B expOB cvOCB_6 _ hvOBCB_6
theorem cvOAAAA_3 : vectorT (get false) 3 [.A,.A,.A,.A] = rd vOAAAA_3 := extend .A expOA cvOAAA_3 _ hvOAAAA_3
theorem cvOAAAC_3 : vectorT (get false) 3 [.A,.A,.A,.C] = rd vOAAAC_3 := extend .A expOA cvOAAC_3 _ hvOAAAC_3
theorem cvOAABB_2 : vectorT (get false) 2 [.A,.A,.B,.B] = rd vOAABB_2 := extend .A expOA cvOABB_2 _ hvOAABB_2
theorem cvOAABB_3 : vectorT (get false) 3 [.A,.A,.B,.B] = rd vOAABB_3 := extend .A expOA cvOABB_3 _ hvOAABB_3
theorem cvOAABB_4 : vectorT (get false) 4 [.A,.A,.B,.B] = rd vOAABB_4 := extend .A expOA cvOABB_4 _ hvOAABB_4
theorem cvOABBB_3 : vectorT (get false) 3 [.A,.B,.B,.B] = rd vOABBB_3 := extend .A expOA cvOBBB_3 _ hvOABBB_3
theorem cvOBAAA_4 : vectorT (get false) 4 [.B,.A,.A,.A] = rd vOBAAA_4 := extend .B expOB cvOAAA_4 _ hvOBAAA_4
theorem cvOBBBB_0 : vectorT (get false) 0 [.B,.B,.B,.B] = rd vOBBBB_0 := extend .B expOB cvOBBB_0 _ hvOBBBB_0
theorem cvOBBBB_2 : vectorT (get false) 2 [.B,.B,.B,.B] = rd vOBBBB_2 := extend .B expOB cvOBBB_2 _ hvOBBBB_2
theorem cvOBBBB_3 : vectorT (get false) 3 [.B,.B,.B,.B] = rd vOBBBB_3 := extend .B expOB cvOBBB_3 _ hvOBBBB_3
theorem cvOBBBB_4 : vectorT (get false) 4 [.B,.B,.B,.B] = rd vOBBBB_4 := extend .B expOB cvOBBB_4 _ hvOBBBB_4
theorem cvOBBCB_6 : vectorT (get false) 6 [.B,.B,.C,.B] = rd vOBBCB_6 := extend .B expOB cvOBCB_6 _ hvOBBCB_6
theorem block0 : compact (get false) false 0 rows0 columns0 = true := by
  refine assemble _ _ _ _ _ vs0 ?_ pass0
  exact (.cons cvOA_0 .nil)
theorem block1 : compact (get false) false 1 rows1 columns1 = true := by
  refine assemble _ _ _ _ _ vs1 ?_ pass1
  exact (.cons cvOA_1 (.cons cvOBB_0 (.cons cvOB_1 (.cons cvOABBB_3 .nil))))
theorem block2 : compact (get false) false 2 rows2 columns2 = true := by
  refine assemble _ _ _ _ _ vs2 ?_ pass2
  exact (.cons cvOA_2 (.cons cvOB_1 (.cons cvOB_3 (.cons cvOB_2 (.cons cvOBBB_3 (.cons cvOABB_2 (.cons cvOBBBB_0 (.cons cvOAAAA_3 (.cons cvOBBB_4 .nil)))))))))
theorem block3 : compact (get false) false 3 rows3 columns3 = true := by
  refine assemble _ _ _ _ _ vs3 ?_ pass3
  exact (.cons cvOA_3 (.cons cvOB_4 (.cons cvOB_2 (.cons cvOB_3 (.cons cvOBB_5 (.cons cvOBBB_3 (.cons cvOBB_1 (.cons cvOBAA_4 (.cons cvOAABB_2 (.cons cvOAAAA_3 (.cons cvOBAA_3 (.cons cvOBBBB_4 .nil))))))))))))
theorem block4 : compact (get false) false 4 rows4 columns4 = true := by
  refine assemble _ _ _ _ _ vs4 ?_ pass4
  exact (.cons cvOA_4 (.cons cvOB_5 (.cons cvOB_3 (.cons cvOB_4 (.cons cvOABB_4 (.cons cvOBBBB_3 (.cons cvOAAAA_3 (.cons cvOBAAA_4 (.cons cvOBBBB_2 .nil)))))))))
theorem block5 : compact (get false) false 5 rows5 columns5 = true := by
  refine assemble _ _ _ _ _ vs5 ?_ pass5
  exact (.cons cvOA_5 (.cons cvOBB_6 (.cons cvOB_5 (.cons cvOBBBB_3 .nil))))
theorem block6 : compact (get false) false 6 rows6 columns6 = true := by
  refine assemble _ _ _ _ _ vs6 ?_ pass6
  exact (.cons cvOA_6 .nil)
theorem block7 : compact (get false) true 0 rows7 columns7 = true := by
  refine assemble _ _ _ _ _ vs7 ?_ pass7
  exact (.cons cvOA_0 .nil)
theorem block8 : compact (get false) true 1 rows8 columns8 = true := by
  refine assemble _ _ _ _ _ vs8 ?_ pass8
  exact (.cons cvOA_1 (.cons cvOBB_0 (.cons cvOC_0 (.cons cvOB_1 (.cons cvOC_1 (.cons cvOABBB_3 .nil))))))
theorem block9 : compact (get false) true 2 rows9 columns9 = true := by
  refine assemble _ _ _ _ _ vs9 ?_ pass9
  exact (.cons cvOA_2 (.cons cvOC_1 (.cons cvOB_1 (.cons cvOB_3 (.cons cvOC_3 (.cons cvOCB_2 (.cons cvOC_2 (.cons cvOBCB_0 (.cons cvOCB_3 (.cons cvOBC_3 (.cons cvOBC_2 (.cons cvOBBB_3 (.cons cvOBCB_4 (.cons cvOAAAC_3 (.cons cvOB_2 .nil)))))))))))))))
theorem block10 : compact (get false) true 3 rows10 columns10 = true := by
  refine assemble _ _ _ _ _ vs10 ?_ pass10
  exact (.cons cvOA_3 (.cons cvOB_4 (.cons cvOC_4 (.cons cvOB_2 (.cons cvOC_2 (.cons cvOBC_4 (.cons cvOCB_3 (.cons cvOCB_4 (.cons cvOCB_1 (.cons cvOBC_2 (.cons cvOBB_1 (.cons cvOCB_2 (.cons cvOBBCB_6 (.cons cvOBC_3 (.cons cvOAAAA_3 (.cons cvOBCB_3 (.cons cvOAABB_3 (.cons cvOAAC_5 (.cons cvOAABB_2 (.cons cvOBBB_4 .nil))))))))))))))))))))
theorem block11 : compact (get false) true 4 rows11 columns11 = true := by
  refine assemble _ _ _ _ _ vs11 ?_ pass11
  exact (.cons cvOA_4 (.cons cvOB_5 (.cons cvOC_5 (.cons cvOB_3 (.cons cvOC_3 (.cons cvOBCB_5 (.cons cvOCB_4 (.cons cvOC_4 (.cons cvOBC_3 (.cons cvOCB_3 (.cons cvOBC_4 (.cons cvOAABB_3 (.cons cvOAAAC_3 (.cons cvOAABB_4 (.cons cvOBBBB_4 .nil)))))))))))))))
theorem block12 : compact (get false) true 5 rows12 columns12 = true := by
  refine assemble _ _ _ _ _ vs12 ?_ pass12
  exact (.cons cvOA_5 (.cons cvOBB_6 (.cons cvOC_6 (.cons cvOB_5 (.cons cvOC_5 (.cons cvOBBBB_3 .nil))))))
theorem block13 : compact (get false) true 6 rows13 columns13 = true := by
  refine assemble _ _ _ _ _ vs13 ?_ pass13
  exact (.cons cvOA_6 .nil)
theorem complete0 : batch0 (get false) = true := by
  simp only [batch0,block0,block1,block2,block3,block4,block5,block6,Bool.and_true]
theorem complete1 : batch1 (get false) = true := by
  simp only [batch1,block7,block8,block9,block10,block11,block12,block13,Bool.and_true]
theorem checkedO : checked false = true := by
  rw [checked_eq]
  simp only [test,Bool.false_eq_true,if_false,if_true,complete0,complete1,Bool.and_true]
end Kinetic.Uniform.Grid.Fast.VI
