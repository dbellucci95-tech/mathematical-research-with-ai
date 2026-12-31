import MonoidPaper.Coordinates

/-! Characterization of the nonempty short-return lengths for overlapping seals. -/
namespace Integral.Short
open Mono
universe u

variable {A : Type u} {r : List A} {j : Nat}

theorem suffix {s : List A} (h : Returns r s) (hs : s.length ≤ r.length) :
    s <:+ r := by
  obtain ⟨v,e⟩ := h
  have H : s <:+ v ++ r := by rw [e]; exact List.suffix_append _ _
  exact suffix_cancel H hs

theorem unique {v w : List (Delta r)}
    (h : (expand v).length = (expand w).length) (hv : (expand v).length ≤ r.length) :
    v = w := by
  apply expand_injective
  obtain ⟨a,ha⟩ := suffix (expanded_returns v) hv
  obtain ⟨b,hb⟩ := suffix (expanded_returns w) (h ▸ hv)
  rcases List.append_eq_append_iff.mp (ha.trans hb.symm) with ⟨t,_,e⟩|⟨t,_,e⟩
  · have l := congrArg List.length e
    simp only [List.length_append] at l
    have ht := List.length_eq_zero_iff.mp (show t.length = 0 by omega)
    simp_all
  · have l := congrArg List.length e
    simp only [List.length_append] at l
    have ht := List.length_eq_zero_iff.mp (show t.length = 0 by omega)
    simp_all

theorem border (hlt : j < r.length) :
    (∃ w : List (Delta r), (expand w).length = j) ↔
      ∃ z, Seals z r ∧ z.length + j = r.length := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨s,e⟩ := expanded_returns w
    rcases List.append_eq_append_iff.mp e with ⟨z,k,m⟩|⟨z,_,m⟩
    · have l := congrArg List.length m
      simp only [List.length_append] at l
      exact ⟨z,⟨List.length_pos_iff.mp (by omega),⟨_,m.symm⟩,⟨_,k.symm⟩⟩,by omega⟩
    · have l := congrArg List.length m
      simp only [List.length_append] at l
      omega
  · rintro ⟨z,⟨_,⟨w,hw⟩,⟨t,ht⟩⟩,e⟩
    have R : Returns r w := by
      refine ⟨t,?_⟩
      calc
        t ++ r = t ++ (z ++ w) := congrArg (t ++ ·) hw.symm
        _ = r ++ w := by rw [← List.append_assoc,ht]
    obtain ⟨v,hv⟩ := expand_exists R
    have l := congrArg List.length hw
    simp only [List.length_append] at l
    exact ⟨v,by rw [hv]; omega⟩

end Integral.Short
