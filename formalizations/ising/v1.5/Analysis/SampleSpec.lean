import Evidence
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
noncomputable section
namespace Sample
abbrev MatR (r : ℕ) := Matrix (Fin r) (Fin r) ℝ
def entry (cols : Rows) (i j : ℕ) : ℝ := ((cols[j]?.getD [])[i]?.getD 0 : ℤ)
def Robust (r : ℕ) (cols : Rows) := ∀ M : MatR r,
  (∀ i j, |(D:ℝ) * M i j - entry cols i.val j.val| ≤ 20000) → IsUnit M
end Sample
