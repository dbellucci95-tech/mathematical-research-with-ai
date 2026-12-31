import VIMaps
import VIGroundRA
import VIGroundRB
import VIGroundRC
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
theorem mirrorRA :
    conjugate mirror (qBase true .A).read (qBase true .A).read := by
  simp only [baseRA]
  unfold conjugate
  decide +kernel
theorem rotateRA :
    conjugate rotate (qBase true .A).read (qBase true .A).read := by
  simp only [baseRA]
  unfold conjugate
  decide +kernel
theorem mirrorRB :
    conjugate mirror (qBase true .B).read (qBase true .B).read := by
  simp only [baseRB]
  unfold conjugate
  decide +kernel
theorem rotateRB :
    conjugate rotate (qBase true .B).read (qBase true .C).read := by
  simp only [baseRB,baseRC]
  unfold conjugate
  decide +kernel
theorem complementRA :
    conjugate complement (qBase true .A).read (qBase true .A).read := by
  simp only [baseRA]
  unfold conjugate
  decide +kernel
theorem complementRB :
    conjugate complement (qBase true .B).read (qBase true .B).read := by
  simp only [baseRB]
  unfold conjugate
  decide +kernel
end Kinetic.Uniform.Grid.Fast.VI
