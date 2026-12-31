import MonoVIFrameIdeals
noncomputable section
namespace Integral.Chart
open Mono Function Finsupp MulOpposite
universe u

variable {A L : Type u} {r : List A} (f : L → Delta r) (p q : List L)

def rem (hr : Unbordered r) (a : L) : List A :=
  ((unbordered_iff hr (f a).property.1).mp (f a).property.2.1).choose
theorem rem_spec (hr : Unbordered r) (a : L) : rem f hr a ++ r = (f a).val :=
  ((unbordered_iff hr (f a).property.1).mp (f a).property.2.1).choose_spec
theorem rem_inj (hr : Unbordered r) (hf : OneToOne f) : Injective (rem f hr) := by
  intro a b h
  apply hf
  apply Subtype.ext
  rw [← rem_spec f hr a,← rem_spec f hr b,h]

theorem rem_initial (hr : Unbordered r) (ne : r ≠ []) (a : L) : Initial r (rem f hr a) := by
  intro u h
  apply List.append_cancel_right (bs:=r)
  rw [rem_spec] at h ⊢
  exact (f a).property.2.2 _ (by simp [ne]) (suffix_long_return _ _) h

theorem rem_terminal (hr : Unbordered r) (ne : r ≠ []) (a : L) : Terminal r (rem f hr a) := by
  intro u hu h
  by_contra e
  have g : u <+: (f a).val := by
    rw [← rem_spec f hr a]
    exact h.trans (List.prefix_append _ _)
  have he := (f a).property.2.2 u e hu g
  have hl := h.length_le
  rw [he,← rem_spec f hr a,List.length_append] at hl
  have hn := List.length_pos_iff.mpr ne
  omega

variable (hr : Unbordered r)
def mL (z : (LI f p q × L) × Presented p q) : World f p q :=
  lc f p q (z.1.1,z.2) * name f p q (rem f hr z.1.2)
def mR (z : (RI f p q × L) × Presented p q) : World f p q :=
  name f p q (rem f hr z.1.2) * rc f p q (z.1.1,z.2)

theorem mL_inj (hf : OneToOne f) (ne : r ≠ []) : Injective (mL f p q hr) := by
  rintro ⟨⟨i,a⟩,s⟩ ⟨⟨j,b⟩,t⟩ h
  have hL (i : LI f p q) (s : Presented p q) : ∃ l v, Initial r l ∧
      lc f p q (i,s) = name f p q (inContext l r [] v) := by
    obtain ⟨l,v,hl,_,e⟩ := i.property
    obtain ⟨s,rfl⟩ := word_onto _ _ s
    rw [left_word,e,mulL]
    exact ⟨_,_,hl,rfl⟩
  obtain ⟨l,v,hl,e⟩ := hL i s
  obtain ⟨k,w,hk,g⟩ := hL j t
  change lc _ _ _ (i,s) * name f p q (rem f hr a) = lc _ _ _ (j,t) * name f p q (rem f hr b) at h
  rw [e,g,← word_mul,← word_mul,word_eq] at h
  simp only [inContext,List.append_nil] at h
  obtain ⟨rfl,u,d⟩ := (presentation_coordinates hl hk (rem_terminal f hr ne a)
    (rem_terminal f hr ne b)).mp h
  have hst := lc_inj f p q hf (a₁:=(i,s)) (a₂:=(j,t))
    (by rw [e,g]; exact (word_eq _ _).mpr (lift_relation d l []))
  obtain ⟨ij,st⟩ := Prod.mk.inj hst
  exact Prod.ext (Prod.ext ij (rem_inj f hr hf u)) st

theorem mR_inj (hf : OneToOne f) (ne : r ≠ []) : Injective (mR f p q hr) := by
  rintro ⟨⟨i,a⟩,s⟩ ⟨⟨j,b⟩,t⟩ h
  have hR (i : RI f p q) (s : Presented p q) : ∃ l v, Terminal r l ∧
      rc f p q (i,s) = name f p q (inContext [] r l v) := by
    obtain ⟨l,v,hl,_,e⟩ := i.property
    obtain ⟨s,rfl⟩ := word_onto _ _ s
    rw [right_word,e,mulR]
    exact ⟨_,_,hl,rfl⟩
  obtain ⟨l,v,hl,e⟩ := hR i s
  obtain ⟨k,w,hk,g⟩ := hR j t
  change name f p q (rem f hr a) * rc _ _ _ (i,s) = name f p q (rem f hr b) * rc _ _ _ (j,t) at h
  rw [e,g,← word_mul,← word_mul,word_eq] at h
  have aux (a : L) (l : List A) (v : List (Delta r)) :
      rem f hr a ++ inContext [] r l v = inContext (rem f hr a) r l v := by
    simp [inContext]
  rw [aux,aux] at h
  obtain ⟨u,rfl,d⟩ := (presentation_coordinates (rem_initial f hr ne a)
    (rem_initial f hr ne b) hl hk).mp h
  have hst := rc_inj f p q hf (a₁:=(i,s)) (a₂:=(j,t))
    (by rw [e,g]; exact (word_eq _ _).mpr (lift_relation d [] l))
  obtain ⟨ij,st⟩ := Prod.mk.inj hst
  exact Prod.ext (Prod.ext ij (rem_inj f hr hf u)) st

end Integral.Chart
