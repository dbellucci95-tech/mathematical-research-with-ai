import GraphPaper.Lower
import GraphPaper.Paper
import GraphPaper.Normalize
import GraphPaper.P4
import GraphPaper.Bridge
import GraphPaper.Wqo
import GraphPaper.Main
import GraphPaper.Prenex
import GraphPaper.Family
import GraphPaper.Witness

namespace SC
theorem embedded_minimal {G : Graph} {n : Nat} (hn : 3 ≤ n) (e : Emb G (host n))
    (h : Sat G phi) : ∀ i, (host n).V i → ∃ j, G.V j ∧ e.f j = i := by
  let S := fun i => ∃ j, G.V j ∧ e.f j = i
  have r := global_phi G (restrict (host n) S)
    ⟨e.f,fun {i} hi => ⟨e.mem hi,i,hi,rfl⟩,e.inj,e.adj⟩ h
  exact (syntactic_minimal hn).2 S r

theorem explicit_family : Closed phi ∧ phi.rank ≤ 7 ∧ Global phi ∧
    ∀ n, 3 ≤ n → HasOrder (host n) (2*n+4) ∧ SMinimal (host n) phi :=
  ⟨logic.1,logic.2.1,global_phi,fun n h => ⟨host_order n,syntactic_minimal h⟩⟩
end SC
