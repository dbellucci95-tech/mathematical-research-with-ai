import GraphPaper.Main
import GraphPaper.Wqo
import GraphPaper.Prenex

namespace SC
open Width
variable {G H : Graph} {p : F} {n : Nat}

/-- The values assigned to out-of-scope variables and the behaviour of
    adjacency outside the vertex set cannot affect a closed sentence. -/
theorem scope_transport (e : Emb G H) (onto : ∀ j, H.V j → ∃ i, G.V i ∧ e.f i = j)
    (p : F) (L : List Nat) (r w : Env) (c : p.scope L = true)
    (a : ∀ i, i ∈ L → G.V (r i) ∧ e.f (r i) = w i) :
    p.eval G r ↔ p.eval H w := by
  induction p generalizing L r w with
  | top => exact Iff.rfl
  | eq i j =>
    simp [F.scope,List.contains_iff_mem] at c
    obtain ⟨x,u⟩ := a i c.1
    obtain ⟨y,v⟩ := a j c.2
    simp only [F.eval,←u,←v]
    exact ⟨congrArg e.f,e.inj x y⟩
  | edge i j =>
    simp [F.scope,List.contains_iff_mem] at c
    obtain ⟨x,u⟩ := a i c.1
    obtain ⟨y,v⟩ := a j c.2
    simp only [F.eval,←u,←v,e.adj x y]
  | neg _ ih => exact not_congr (ih L r w c a)
  | conj _ _ i j | disj _ _ i j | imp _ _ i j | iff _ _ i j =>
    simp [F.scope] at c
    simp only [F.eval,i _ _ _ c.1 a,j _ _ _ c.2 a]
  | ex i p ih | all i p ih =>
    have step (x : Nat) (v : G.V x) :
        p.eval G (put r i x) ↔ p.eval H (put w i (e.f x)) := by
      apply ih (i::L) _ _ c
      intro j m
      by_cases q : j = i
      · simp [put,q,v]
      simpa [put,q] using a j ((List.mem_cons.mp m).resolve_left q)
    first
    | exact ⟨fun ⟨x,v,h⟩ => ⟨e.f x,e.mem v,(step x v).mp h⟩,by
        rintro ⟨y,v,h⟩
        obtain ⟨x,u,rfl⟩ := onto y v
        exact ⟨x,u,(step x u).mpr h⟩⟩
    | exact ⟨by
        intro h y v
        obtain ⟨x,u,rfl⟩ := onto y v
        exact (step x u).mp (h x u),fun h x u => (step x u).mpr (h _ (e.mem u))⟩

theorem sentence_iso (e : Emb G H) (onto : ∀ j, H.V j → ∃ i, G.V i ∧ e.f i = j)
    (c : Closed p) : Sat G p ↔ Sat H p :=
  scope_transport e onto p [] _ _ c (by simp)

theorem exact_widths (hn : 3 ≤ n) :
    (∀ lin, CW 3 lin (host n) ∧ ∀ k, k < 3 → ¬ CW k lin (host n)) ∧
    TW 1 (host n) ∧ ∀ k, k < 1 → ¬ TW k (host n) := by
  refine ⟨fun _ => ⟨host_cw hn,?_⟩,host_tw hn,?_⟩
  · rintro k hk ⟨l,h⟩
    exact (co_cw h (by omega)).1.free (host_path hn)
  · intro k hk
    have e : k = 0 := by omega
    rw [e]
    exact fun h => (tw_zero h).free (host_path hn)

theorem empty_rejected (h : ¬ ∃ i, G.V i) : ¬ Sat G phi ∧ ¬ Sat G prenex := by
  rw [prenex_iff,semPhi]
  have no : ¬ Holds G := fun ⟨s,_,_,p,_⟩ => h ⟨s,p.1⟩
  exact ⟨no,no⟩
end SC
