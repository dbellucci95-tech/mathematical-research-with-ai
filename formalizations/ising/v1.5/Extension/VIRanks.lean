import VIFinalO
import VIFinalR
namespace Kinetic.Uniform.Grid.Fast
open Sample
theorem endpoint_ranks (z : Bool) (b k : ℝ) (nk : k ≠ 0) (p : params z b k) :
    endpointRank b k nk false = 40 ∧ endpointRank b k nk true = 64 := by
  apply rank_checked z b k nk p
  cases z
  · exact VI.checkedO
  · exact VI.checkedR

theorem attained (z : Bool) :
    ∃ (b k : ℝ) (nk : k ≠ 0), params z b k ∧
      endpointRank b k nk false = 40 ∧ endpointRank b k nk true = 64 := by
  obtain ⟨b,k,nk,p⟩ := admissible z
  exact ⟨b,k,nk,p,endpoint_ranks z b k nk p⟩
end Kinetic.Uniform.Grid.Fast
