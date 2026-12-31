import VIMaps
import VIGroundOA
import VIGroundOB
import VIGroundOC
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
theorem mirrorOA :
    conjugate mirror (qBase false .A).read (qBase false .A).read := by
  simp only [baseOA]
  unfold conjugate
  decide +kernel
theorem rotateOA :
    conjugate rotate (qBase false .A).read (qBase false .A).read := by
  simp only [baseOA]
  unfold conjugate
  decide +kernel
theorem mirrorOB :
    conjugate mirror (qBase false .B).read (qBase false .B).read := by
  simp only [baseOB]
  unfold conjugate
  decide +kernel
theorem rotateOB :
    conjugate rotate (qBase false .B).read (qBase false .C).read := by
  simp only [baseOB,baseOC]
  unfold conjugate
  decide +kernel
theorem invalid_flip : ¬ conjugate complement (qBase false .A).read (qBase false .A).read := by
  intro h
  have E := h 0 1
  rw [baseOA] at E
  exact (by decide +kernel : rd (qOA 1) 0 ≠ rd (qOA (complement 1)) (complement 0)) E
end Kinetic.Uniform.Grid.Fast.VI
