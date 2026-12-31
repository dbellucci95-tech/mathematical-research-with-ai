import VIRanks
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample Ising
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem orientation (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    (transfer b k nk [.A,.B]).mulVec (terminal 0) (decode 1) <
    (transfer b k nk [.B,.A]).mulVec (terminal 0) (decode 1) := by
  have bu : Box (terminal 0) := by
    intro x
    simp only [terminal]
    split <;> norm_num
  have ab := scaled_error b k nk bu (steps [.A,.B]) (by simp [steps]) (decode 1)
  have ba := scaled_error b k nk bu (steps [.B,.A]) (by simp [steps]) (decode 1)
  have ab' := extend .A expRA cvRB_0 (step rRA vRB_0) (by decide +kernel)
  have ba' := extend .B expRB cvRA_0 (step rRB vRA_0) (by decide +kernel)
  rw [←transfer_history, ←cast_vector true b k nk p, ←vector_eq, ab',realN,
    mul_div_cancel₀ _ D_pos.ne'] at ab
  rw [←transfer_history, ←cast_vector true b k nk p, ←vector_eq, ba',realN,
    mul_div_cancel₀ _ D_pos.ne'] at ba
  have h : (rd (step rRA vRB_0) 1 : ℝ) + 38744 < (rd (step rRB vRA_0) 1 : ℝ) := by
    exact_mod_cast (by decide +kernel : rd (step rRA vRB_0) 1 + 38744 < rd (step rRB vRA_0) 1)
  apply lt_of_mul_lt_mul_left _ D_pos.le
  change (Sample.D:ℝ) * _ < (Sample.D:ℝ) * _
  linarith only [(abs_lt.mp ab).2,(abs_lt.mp ba).1,h]
end Kinetic.Uniform.Grid.Fast.VI
