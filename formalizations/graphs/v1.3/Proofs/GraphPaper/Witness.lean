import GraphPaper.Defs
namespace SC
theorem qf_same (G : Graph) (S : Nat → Prop) (q : F) (r : Env) (hq : q.rank = 0) :
    q.eval G r ↔ q.eval (restrict G S) r := by
  induction q with
  | top | eq | edge => exact Iff.rfl
  | neg _ ih => exact not_congr (ih hq)
  | conj p q i j | disj p q i j | imp p q i j | iff p q i j =>
    simp only [F.rank] at hq
    simp only [F.eval,i (by omega),j (by omega)]
  | ex | all => simp [F.rank] at hq
theorem witnesses (G : Graph) (l : List Nat) (q : F) (r : Env) (hq : q.rank = 0)
    (t : (exs l q).eval G r) :
    ∃ k : List Nat, k.length = l.length ∧
      ∀ S : Nat → Prop, (∀ v, v ∈ k → S v) → (exs l q).eval (restrict G S) r := by
  induction l generalizing r with
  | nil => exact ⟨[],rfl,fun S _ => (qf_same G S q r hq).mp t⟩
  | cons i l ih =>
    change ∃ a, G.V a ∧ (exs l q).eval G (put r i a) at t
    obtain ⟨a,ha,s⟩ := t
    obtain ⟨k,e,p⟩ := ih _ s
    exact ⟨a::k,by simp [e],fun S j => ⟨a,⟨ha,j _ (by simp)⟩,
      p S (fun v hv => j v (by simp [hv]))⟩⟩

theorem count_le {l k : List Nat} (h : l.Nodup) (s : ∀ i, i ∈ l → i ∈ k) :
    l.length ≤ k.length := by
  induction l generalizing k with
  | nil => simp
  | cons i l ih =>
    have u := List.nodup_cons.mp h
    have m := s i (by simp)
    have t : l.length ≤ (k.erase i).length := by
      apply ih u.2
      intro j hj
      have ne : j ≠ i := fun e => u.1 (e ▸ hj)
      exact (List.mem_erase_of_ne ne).mpr (s j (by simp [hj]))
    have := List.length_erase_of_mem m
    have pos := List.length_pos_of_mem m
    rw [List.length_cons]
    omega
theorem bounded_of_ex {C : Graph → Prop} (hc : Hered C) {p : F}
    (h : ∃ q, ExistsFO q ∧ ∀ G, C G → (Sat G p ↔ Sat G q)) :
    ∃ b, ∀ G n, C G → SMinimal G p → HasOrder G n → n ≤ b := by
  obtain ⟨q,⟨_,l,u,m,rfl⟩,e⟩ := h
  refine ⟨l.length,?_⟩
  rintro G n g t ⟨k,hk,hv,rfl⟩
  obtain ⟨w,sw,qw⟩ := witnesses G l u _ m ((e G g).mp t.1)
  let S := fun v => v ∈ w
  have sm := t.2 S ((e (restrict G S) (hc g ⟨id,fun h => h.1,fun _ _ h => h,fun _ _ => Iff.rfl⟩)).mpr
    (qw S (fun _ x => x)))
  exact Nat.le_trans (count_le hk (fun v h => sm v ((hv v).mp h))) (Nat.le_of_eq sw)
end SC
