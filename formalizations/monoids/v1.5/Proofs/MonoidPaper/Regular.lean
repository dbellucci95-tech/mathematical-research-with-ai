import MonoidPaper.OuterSpec
import MonoidPaper.Combined
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u} {r p x y a b w : List A}

theorem aug_descends (hx : x ≠ []) (hy : y ≠ []) (h : Rel x y a b) :
    a = [] ↔ b = [] := by
  induction h with
  | same => exact Iff.rfl
  | step => simp [hx,hy]
  | flip _ ih => exact ih.symm
  | chain _ _ ih ih' => exact ih.trans ih'

theorem power_return (h : Returns r p) (e : Rel x y (r ++ p) r) (ne : p ≠ []) (n : Nat) :
    ∃ t, Returns r t ∧ Rel x y (r ++ t) r ∧ n ≤ t.length := by
  induction n with
  | zero => exact ⟨[],by simp [Returns],by simpa using Rel.same (x:=x) (y:=y) r,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨t,g,j,k⟩ := ih
    refine ⟨p++t,(return_append h).mpr g,?_,?_⟩
    · rw [← List.append_assoc]
      exact .chain (rel_product e (.same _)) j
    · have := List.length_pos_iff.mpr ne
      rw [List.length_append]
      omega

theorem regular_witness (h : Returns r p) (e : Rel x y (r ++ p) r) (ne : p ≠ []) :
    ∃ w, Rel x y (r ++ w ++ r) r := by
  obtain ⟨t,g,j,k⟩ := power_return h e ne r.length
  obtain ⟨w,eq⟩ := (return_long_iff k).mp g
  exact ⟨w,by rw [List.append_assoc,eq]; exact j⟩

theorem regular_splitting (e : Rel x y (r ++ w ++ r) r) : RegularSpec x y r := by
  have g : Rel x y (r ++ (w ++ r)) r := by rwa [← List.append_assoc]
  refine ⟨w,e,?_,?_,?_,?_,?_,?_⟩
  · simpa [List.append_assoc] using rel_product (.same w) e
  · simpa [List.append_assoc] using rel_product e (.same w)
  · intro a
    constructor
    · rintro ⟨b,h⟩
      exact ⟨b++r,.chain h (by simpa using rel_product (.same b) (.flip g))⟩
    · rintro ⟨b,h⟩
      exact ⟨b++w,by simpa using h⟩
  · intro a
    constructor
    · rintro ⟨b,h⟩
      exact ⟨r++b,.chain h (by simpa using rel_product (.flip e) (.same b))⟩
    · rintro ⟨b,h⟩
      exact ⟨w++b,by simpa using h⟩
  · intro a b
    constructor
    · intro h
      simpa using rel_product h (.same w)
    · intro h
      exact .chain (rel_product (.same a) (.flip e))
        (.chain (by simpa using rel_product h (.same r)) (rel_product (.same b) e))
  · intro a b
    constructor
    · intro h
      simpa using rel_product (.same w) h
    · intro h
      exact .chain (rel_product (.flip e) (.same a))
        (.chain (by simpa using rel_product (.same r) h) (rel_product e (.same b)))

theorem empty_side_regular {p v : List (Delta r)}
    (enc : Encodes x y r p v) (ne : first p v ≠ second p v)
    (empty : first p v = [] ∨ second p v = []) : RegularSpec x y r := by
  obtain ⟨_,_,rfl,rfl⟩ := enc
  have mp : (first p v).map Subtype.val = p := List.attachWith_map_subtype_val _
  have mv : (second p v).map Subtype.val = v := List.attachWith_map_subtype_val _
  rcases empty with eq|eq
  · have hp : p = [] := by rw [← mp,eq]; rfl
    have hh : expand v ≠ [] := by
      intro g
      have hv : v = [] := expand_injective _ [] g
      exact ne (by simp [first,second,hp,hv])
    simp only [hp,show expand (r:=r) [] = [] from rfl,List.append_nil]
    have k : Rel r (r ++ expand v) (r ++ expand v) r := by
      simpa using Rel.flip (Rel.step (x:=r) (y:=r++expand v) [] [])
    obtain ⟨w,hw⟩ := regular_witness (expanded_returns v) k hh
    exact regular_splitting hw
  · have hv : v = [] := by rw [← mv,eq]; rfl
    have hh : expand p ≠ [] := by
      intro g
      have hp : p = [] := expand_injective _ [] g
      exact ne (by simp [first,second,hp,hv])
    simp only [hv,show expand (r:=r) [] = [] from rfl,List.append_nil]
    have k : Rel (r ++ expand p) r (r ++ expand p) r := by
      simpa using Rel.step (x:=r++expand p) (y:=r) [] []
    obtain ⟨w,hw⟩ := regular_witness (expanded_returns p) k hh
    exact regular_splitting hw
end Mono
