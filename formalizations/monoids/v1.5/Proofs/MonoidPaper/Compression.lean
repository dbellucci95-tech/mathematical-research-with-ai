import MonoidPaper.Spec
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u} {r p q x y t : List A}

theorem shortest_word (P : List A → Prop) (h : ∃ t, P t) :
    ∃ t, P t ∧ ∀ s, P s → t.length ≤ s.length := by
  suffices ∀ n : Nat, ∀ t, t.length = n → P t →
      ∃ t, P t ∧ ∀ s, P s → t.length ≤ s.length by
    obtain ⟨t,ht⟩ := h
    exact this _ t rfl ht
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t len ht
    by_cases small : ∃ s, P s ∧ s.length < n
    · obtain ⟨s,hs,ls⟩ := small
      exact ih s.length ls s rfl hs
    · exact ⟨t,ht,fun s hs => Nat.le_of_not_gt fun lt => small ⟨s,hs,len ▸ lt⟩⟩

theorem shortest_unbordered (h : Shortest r x y) : Unbordered r := by
  intro s hs
  have tr {z : List A} (hz : Seals r z) : Seals s z :=
    ⟨hs.1, hs.2.1.trans hz.2.1, hs.2.2.trans hz.2.2⟩
  exact h.2 _ ⟨tr h.1.1,tr h.1.2⟩

theorem suffix_cancel (h : r <:+ x ++ t) (le : r.length ≤ t.length) : r <:+ t := by
  obtain ⟨s,hs⟩ := h
  rcases List.append_eq_append_iff.mp hs with ⟨a,_,e⟩|⟨a,_,e⟩
  · have l := congrArg List.length e
    simp only [List.length_append] at l
    have := List.length_eq_zero_iff.mp (show a.length = 0 by omega)
    simp [this] at e
    exact e ▸ List.suffix_refl _
  · exact ⟨a,e.symm⟩

theorem return_append (h : Returns r p) : Returns r (p ++ q) ↔ Returns r q := by
  obtain ⟨s,hs⟩ := h
  unfold Returns
  rw [← List.append_assoc,← hs,List.append_assoc]
  constructor
  · exact fun g => suffix_cancel g (by simp)
  · exact fun g => g.trans (List.suffix_append _ _)

theorem no_short_return (h : Unbordered r) (g : Returns r t) (ne : t ≠ []) :
    r.length ≤ t.length := by
  apply Classical.byContradiction
  intro lt
  obtain ⟨s,e⟩ := g
  rcases List.append_eq_append_iff.mp e with ⟨z,k,m⟩|⟨z,_,m⟩
  · have l := congrArg List.length m
    simp only [List.length_append] at l
    have nz : z ≠ [] := List.length_pos_iff.mp (by omega)
    have lz := h z ⟨nz,⟨t,m.symm⟩,⟨s,k.symm⟩⟩
    have := List.length_pos_iff.mpr ne
    omega
  · have l := congrArg List.length m
    simp only [List.length_append] at l
    omega

theorem expanded_returns (w : List (Delta r)) : Returns r (expand w) := by
  induction w with
  | nil => simp [Returns,expand]
  | cons a w ih => exact (return_append a.property.2.1).mpr ih

theorem expand_length (w : List (Delta r)) : w.length ≤ (expand w).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have := List.length_pos_iff.mpr a.property.1
    change (a::w).length ≤ (a.val ++ expand w).length
    simp only [List.length_cons,List.length_append]
    omega

theorem expand_exists (h : Returns r t) : ∃ w : List (Delta r), expand w = t := by
  suffices ∀ n : Nat, ∀ z : List A, z.length = n → Returns r z →
      ∃ w : List (Delta r), expand w = z by exact this _ _ rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z l g
    by_cases ze : z = []
    · exact ⟨[],ze.symm⟩
    obtain ⟨s,⟨sn,ret,pre⟩,mini⟩ :=
      shortest_word (fun s => s ≠ [] ∧ Returns r s ∧ s <+: z)
        ⟨z,ze,g,List.prefix_refl _⟩
    have atom : Atomic r s := ⟨sn,ret,fun u un hu su =>
      su.eq_of_length_le (mini u ⟨un,hu,su.trans pre⟩)⟩
    obtain ⟨b,e⟩ := pre
    have low : b.length < n := by
      have := List.length_pos_iff.mpr sn
      rw [← l,← e,List.length_append]
      omega
    obtain ⟨w,ew⟩ := ih _ low b rfl ((return_append ret).mp (e.symm ▸ g))
    exact ⟨⟨s,atom⟩ :: w,show s ++ expand w = z by rw [ew,e]⟩

theorem expand_injective (w v : List (Delta r)) (h : expand w = expand v) : w = v := by
  induction w generalizing v with
  | nil =>
    have le := expand_length v
    rw [← h] at le
    exact (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)).symm
  | cons a w ih =>
    cases v with
    | nil =>
      have le := expand_length (a :: w)
      rw [h] at le
      simp [expand] at le
    | cons b v =>
      change a.val ++ expand w = b.val ++ expand v at h
      have eq : a = b := by
        apply Subtype.ext
        rcases List.append_eq_append_iff.mp h with ⟨c,k,_⟩|⟨c,k,_⟩
        · exact b.property.2.2 _ a.property.1 a.property.2.1 ⟨c,k.symm⟩
        · exact (a.property.2.2 _ b.property.1 b.property.2.1 ⟨c,k.symm⟩).symm
      subst b
      rw [ih _ (List.append_cancel_left h)]

theorem coding (r : List A) : CodingSpec r := by
  intro t
  constructor
  · intro h
    obtain ⟨w,hw⟩ := expand_exists h
    exact ⟨w,hw,fun v hv => expand_injective v w (hv.trans hw.symm)⟩
  · rintro ⟨w,rfl,_⟩
    exact expanded_returns w

theorem used_listed (p q : List (Delta r)) : Listed (Used p q) :=
  ⟨(p++q).attach,List.mem_attach _⟩

theorem compress (ne : x ≠ y) (common : ∃ r, Common r x y) :
    ∃ r, ∃ p q : List (Delta r), Encodes x y r p q ∧
      first p q ≠ second p q ∧
      (first p q).length + (second p q).length < x.length + y.length := by
  obtain ⟨r,⟨a,b⟩,least⟩ := shortest_word (fun t => Common t x y) common
  have sh : Shortest r x y := ⟨⟨a,b⟩,least⟩
  obtain ⟨s,e⟩ := a.2.1
  obtain ⟨t,f⟩ := b.2.1
  obtain ⟨p,hp⟩ := expand_exists (r:=r) (t:=s) (by unfold Returns; rw [e]; exact a.2.2)
  obtain ⟨q,hq⟩ := expand_exists (r:=r) (t:=t) (by unfold Returns; rw [f]; exact b.2.2)
  rw [← hp] at e
  rw [← hq] at f
  refine ⟨r,p,q,⟨sh,shortest_unbordered sh,e.symm,f.symm⟩,?_,?_⟩
  · intro bad
    have eq := congrArg (List.map Subtype.val) bad
    unfold first second at eq
    rw [List.attachWith_map_subtype_val,List.attachWith_map_subtype_val] at eq
    exact ne (e.symm.trans (eq.symm ▸ f))
  · have l := expand_length p
    have k := expand_length q
    have := List.length_pos_iff.mpr a.1
    simp only [first,second,List.length_attachWith,← e,← f,List.length_append]
    omega

theorem induction_principle (F : Assertion.{u}) (fre : FreeCase F)
    (sp : SpecialCase F) (inc : IrreducibleCase F) (tr : ShortTransfer F) : AllCases F := by
  suffices ∀ n : Nat, ∀ {A : Type u}, Listed A → ∀ x y : List A,
      x.length + y.length = n → F x y by
    intro A a x y
    exact this _ a x y rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A a x y l
    by_cases eq : x = y
    · exact eq ▸ fre a x
    by_cases ex : x = []
    · exact sp a x y eq (.inl ex)
    by_cases ey : y = []
    · exact sp a x y eq (.inr ey)
    by_cases h : ∃ r, Common r x y
    · obtain ⟨r,p,q,enc,neq,len⟩ := compress eq h
      exact tr a x y r p q enc neq (ih _ (l ▸ len) (used_listed p q) _ _ rfl)
    exact inc a x y eq ex ey h
end Mono
