import IsingPaper.Definitions
namespace Ising
set_option autoImplicit false
open Classical

theorem statesExist (n : Nat) : ∃ L : List (X n), StateList L := by
  have cover (r : List (Fin n)) :
      ∃ L : List (X n), ∀ x : X n, ∃ y, y ∈ L ∧ ∀ i, i ∈ r → y i = x i := by
    induction r with
    | nil =>
      exact ⟨[fun _ => false],fun _ => ⟨_,List.mem_singleton_self _,fun i h => by contradiction⟩⟩
    | cons i r ih =>
      obtain ⟨L,h⟩ := ih
      let g := fun (b : Bool) (x : X n) (j : Fin n) => if j=i then b else x j
      refine ⟨L.map (g false) ++ L.map (g true),?_⟩
      intro x
      obtain ⟨y,hy,e⟩ := h x
      refine ⟨g (x i) y,?_,?_⟩
      · cases x i
        · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨y,hy,rfl⟩))
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y,hy,rfl⟩))
      intro k hk
      by_cases d : k=i
      · simp [g,d]
      simp [g,d,e k ((List.mem_cons.mp hk).resolve_left d)]
  have unique (L : List (X n)) : ∃ r : List (X n), r.Nodup ∧ ∀ x ∈ L, x ∈ r := by
    induction L with
    | nil => exact ⟨[], by simp⟩
    | cons i l ih =>
      obtain ⟨r,d,h⟩ := ih
      by_cases e : i ∈ r
      · refine ⟨r,d,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|u
        · exact e
        exact h x u
      refine ⟨i::r,List.nodup_cons.mpr ⟨e,d⟩,?_⟩
      intro x hx
      exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (h x))
  obtain ⟨L,h⟩ := cover (List.ofFn id)
  obtain ⟨r,d,v⟩ := unique L
  refine ⟨r,d,?_⟩
  intro x
  obtain ⟨y,a,b⟩ := h x
  have e : y = x := funext fun i => b _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact e ▸ v y a

end Ising
