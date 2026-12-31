import VIRanks
noncomputable section
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample Ising
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def allMinus (b k : ℝ) (nk : k ≠ 0) (a : Letter) (i : Idx) : ℝ :=
  (transfer b k nk [a]).mulVec (terminal 0) (decode i)

theorem oneCell (b k : ℝ) (nk : k ≠ 0) (p : params true b k)
    (a : Letter) (i : Idx) (v : Row) (n : ℕ)
    (eq : vectorT (get true) 0 [a] = rd v) (val : rd v i = n) :
    |(10^26 : ℝ) * allMinus b k nk a i - n| < 19372 := by
  have bu : Box (terminal 0) := by
    intro x
    simp only [terminal]
    split <;> norm_num
  have e := scaled_error b k nk bu (steps [a]) (by simp [steps]) (decode i)
  rw [←transfer_history, ←cast_vector true b k nk p, ←vector_eq, eq, val, realN,
    mul_div_cancel₀ _ D_pos.ne'] at e
  rw [show (Sample.D : ℝ) = 10^26 by norm_num [Sample.D]] at e
  exact e

def bin6 (x : ℝ) (n : ℕ) := |1000000*x - n| < 1/2

theorem revised_mirror (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    bin6 (allMinus b k nk .B 2) 107065 ∧
    bin6 (allMinus b k nk .B 32) 107065 ∧
    bin6 (allMinus b k nk .C 2) 793137 ∧
    bin6 (allMinus b k nk .C 32) 129778 ∧
    bin6 (allMinus b k nk .C 2 - allMinus b k nk .C 32) 663358 := by
  have b1 := abs_lt.mp (oneCell b k nk p .B 2 _ 10706536419184947190381879 cvRB_0 (by decide +kernel))
  have b5 := abs_lt.mp (oneCell b k nk p .B 32 _ 10706536419184947190381879 cvRB_0 (by decide +kernel))
  have c1 := abs_lt.mp (oneCell b k nk p .C 2 _ 79313682181655816447179395 cvRC_0 (by decide +kernel))
  have c5 := abs_lt.mp (oneCell b k nk p .C 32 _ 12977844645805736636278341 cvRC_0 (by decide +kernel))
  simp only [bin6,abs_lt]
  norm_num at b1 b5 c1 c5 ⊢
  constructor
  · constructor <;> linarith only [b1.1,b1.2]
  constructor
  · constructor <;> linarith only [b5.1,b5.2]
  constructor
  · constructor <;> linarith only [c1.1,c1.2]
  constructor
  · constructor <;> linarith only [c5.1,c5.2]
  constructor <;> linarith only [c1.1,c1.2,c5.1,c5.2]
end Kinetic.Uniform.Grid.Fast.VI
