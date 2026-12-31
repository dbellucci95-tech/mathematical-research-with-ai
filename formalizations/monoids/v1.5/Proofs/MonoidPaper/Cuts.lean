import MonoidPaper.Coordinates
/-! Detect the kernel injection for an unbordered seal by counting its occurrences. -/
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u} {r x y v w t : List A}
def Safe (r v w : List A) :=
  ∀ t, t ≠ [] → t <:+ v → r <+: t ++ w → r <+: t

theorem prefix_cancel (h : r <+: t ++ w) (le : r.length ≤ t.length) : r <+: t := by
  obtain ⟨s,e⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨a,ha,_⟩|⟨a,ha,_⟩
  · exact ⟨a,ha.symm⟩
  · rw [ha,List.length_append] at le
    have := List.length_eq_zero_iff.mp (show a.length = 0 by omega)
    simp [ha,this]

theorem safe_before (h : Unbordered r) (g : r <+: w) : Safe r v w := by
  rintro t ne _ ⟨s,e⟩
  rcases List.append_eq_append_iff.mp e with ⟨a,ha,_⟩|⟨a,ha,hw⟩
  · exact ⟨a,ha.symm⟩
  · by_cases na : a = []
    · simp [ha,na]
    have l := congrArg List.length ha
    rw [List.length_append] at l
    obtain ⟨b,hb⟩ := g
    have pre : a <+: r := prefix_cancel ⟨s,hw.symm.trans hb.symm⟩ (by omega)
    have := h a ⟨na,pre,⟨t,ha.symm⟩⟩
    have := List.length_pos_iff.mpr ne
    omega

theorem safe_after (h : Unbordered r) (w : List A) : Safe r r w := by
  intro t ne su pre
  obtain ⟨s,e⟩ := pre
  have hh := List.prefix_append t w
  rw [← e] at hh
  have p := prefix_cancel hh su.length_le
  have pre : r <+: t ++ w := ⟨s,e⟩
  exact prefix_cancel pre (h t ⟨ne,p,su⟩)

open scoped Classical in
noncomputable def cut (r : List A) : (List A → List A → Int) → List A → Int
| _, [] => 0
| f, a::v =>
  (if r <+: a::v then f [] ((a::v).drop r.length) else 0) +
  cut r (fun l q => f (a::l) q) v

theorem cut_split (s : Safe r v w) (f : List A → List A → Int) :
    cut r f (v ++ w) =
    cut r (fun a b => f a (b ++ w)) v + cut r (fun a b => f (v ++ a) b) w := by
  induction v generalizing f with
  | nil => simp [cut]
  | cons a v ih =>
    have sub : Safe r v w :=
      fun t ne su => s t ne (su.trans (show v <:+ a::v from ⟨[a],rfl⟩))
    have iff : r <+: a::v ++ w ↔ r <+: a::v :=
      ⟨s _ (List.cons_ne_nil _ _) (List.suffix_refl _),
       fun h => h.trans (List.prefix_append _ _)⟩
    rw [List.cons_append,cut,cut,ih sub]
    by_cases h : r <+: a::v
    · have hp := iff.mpr h
      rw [List.cons_append] at hp
      rw [if_pos hp,if_pos h,← List.cons_append,List.drop_append_of_le_length h.length_le]
      simp [Int.add_assoc]
    · have hp := mt iff.mp h
      rw [List.cons_append] at hp
      rw [if_neg hp,if_neg h]
      simp

theorem cut_short (lt : v.length < r.length) (f : List A → List A → Int) :
    cut r f v = 0 := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih =>
    have np : ¬ r <+: a::v := fun h => Nat.not_le.mpr lt h.length_le
    rw [cut,if_neg np,ih (by simp only [List.length_cons] at lt; omega),Int.add_zero]

theorem cut_self (ne : r ≠ []) (f : List A → List A → Int) :
    cut r f r = f [] [] := by
  cases r with
  | nil => contradiction
  | cons a r =>
    rw [cut,if_pos (List.prefix_refl _),cut_short (by simp),Int.add_zero,List.drop_eq_nil_of_le (Nat.le_refl _)]

theorem cut_separated (ne : r ≠ []) (h : Unbordered r) (a b : List A)
    (f : List A → List A → Int) :
    cut r f (a ++ r ++ b) =
      cut r (fun l q => f l (q ++ (r ++ b))) a + (f a b +
      cut r (fun l q => f (a ++ r ++ l) q) b) := by
  rw [List.append_assoc,cut_split (safe_before h (List.prefix_append _ _)),
    cut_split (safe_after h b),cut_self ne]
  simp [List.append_assoc]
end Mono
