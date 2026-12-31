import MonoIdeal
noncomputable section
namespace Integral
open Mono Function
universe u
variable {A : Type u} {r x y : List A}

def emptyValue : List A → ℤ
| [] => 1
| _::_ => 0

def augmentationMon (h : ∀ a b, Rel x y a b → (a = [] ↔ b = [])) :
    Presented x y →* ℤ where
  toFun := Quotient.lift emptyValue (by
    intro a b k
    have H := h _ _ k
    cases a <;> cases b <;> simp_all [emptyValue])
  map_one' := rfl
  map_mul' := by
    intro a b
    obtain ⟨s,rfl⟩ := word_onto x y a
    obtain ⟨t,rfl⟩ := word_onto x y b
    change emptyValue (s++t) = emptyValue s * emptyValue t
    cases s <;> simp [emptyValue]
def augmentation (h : ∀ a b, Rel x y a b → (a = [] ↔ b = [])) :
    R x y →ₐ[ℤ] ℤ := MonoidAlgebra.lift ℤ _ _ (augmentationMon h)

theorem augmentation_on (h : ∀ a b, Rel x y a b → (a = [] ↔ b = [])) (v) :
    augmentation h (basisWord x y v) = emptyValue v := by
  rw [augmentation,MonoidAlgebra.lift_of]
  rfl

theorem compressed_aug (hx : x ≠ []) (hy : y ≠ []) :
    ∃ e : R x y →ₐ[ℤ] ℤ, ∀ v, e (basisWord x y v) = emptyValue v :=
  ⟨_,augmentation_on (x:=x) (y:=y) (fun _ _ h => aug_descends hx hy h)⟩

def scalarPart (A : Type u) : S A →ₐ[ℤ] ℤ :=
  augmentation (x:=[]) (y:=[]) (fun _ _ h => by rw [rel_free h])

def longSpan (r : List A) : AddSubgroup (S (Delta r)) := AddSubgroup.closure
    {v | ∃ t : List (Delta r), r.length ≤ (expand t).length ∧ mon t = v}

theorem scalar_word (t : List A) : scalarPart A (mon t) = emptyValue t :=
  augmentation_on _ _

theorem long_remainder (h : Unbordered r) (v : S (Delta r)) :
    v - scalarPart (Delta r) v • (1 : S (Delta r)) ∈ longSpan r := by
  obtain ⟨z,rfl⟩ := word_surj [] [] v
  induction z with
  | zero => simp only [val,map_zero,zero_smul,sub_zero]; exact (longSpan r).zero_mem
  | gen t =>
    change mon t - scalarPart (Delta r) (mon t) • (1 : S (Delta r)) ∈ longSpan r
    rw [scalar_word]
    cases t with
    | nil =>
      have he : mon ([] : List (Delta r)) = 1 :=
        map_one (MonoidAlgebra.of ℤ (Presented [] []))
      rw [he,emptyValue,one_smul,sub_self]; exact (longSpan r).zero_mem
    | cons a t =>
      rw [emptyValue,zero_smul,sub_zero]
      apply AddSubgroup.subset_closure
      refine ⟨a::t,no_short_return h (expanded_returns _) ?_,rfl⟩
      intro he
      have hh := expand_length (a::t)
      rw [he] at hh
      simp at hh
  | add a b i j =>
    simp only [val,map_add,add_smul,add_sub_add_comm]
    exact (longSpan r).add_mem i j
  | neg a i =>
    simp only [val,map_neg,neg_smul]
    rw [neg_sub_neg,← neg_sub]
    exact (longSpan r).neg_mem i

theorem balancing (h : Unbordered r) (hn : r ≠ []) :
    Surjective (scalarPart (Delta r)) ∧ (scalarPart (Delta r)).toAddMonoidHom.ker = longSpan r := by
  constructor
  · intro n
    exact ⟨n • (1 : S (Delta r)),by rw [map_zsmul,map_one,smul_eq_mul,mul_one]⟩
  apply le_antisymm
  · intro u hu
    change scalarPart (Delta r) u = 0 at hu
    have H := long_remainder h u
    rw [hu,zero_smul,sub_zero] at H
    exact H
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨t,k,rfl⟩
    change scalarPart (Delta r) (mon t) = 0
    rw [scalar_word]
    cases t with
    | nil => exact (hn (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero k))).elim
    | cons => rfl

theorem no_zero_aug (a : A) (e : R [a,a] [] →ₐ[ℤ] ℤ) :
    e (basisWord [a,a] [] [a]) ≠ 0 := by
  have h : Rel [a,a] [] [a,a] [] := by simpa using Rel.step (x:=[a,a]) (y:=[]) [] []
  have eq : basisWord [a,a] [] [a] * basisWord [a,a] [] [a] = 1 := by
    unfold basisWord
    rw [← map_mul,← word_mul]
    change MonoidAlgebra.of ℤ _ (word [a,a] [] [a,a]) = 1
    rw [(word_eq _ _).mpr h]
    exact map_one _
  intro k
  have m := congrArg e eq
  rw [map_mul,k,zero_mul,map_one] at m
  exact zero_ne_one m
end Integral
