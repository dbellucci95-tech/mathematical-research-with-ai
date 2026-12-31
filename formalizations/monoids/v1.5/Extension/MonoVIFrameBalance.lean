import MonoAugment
import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-! The short-return ring for arbitrary seals and its filtration by expanded length. -/
noncomputable section
namespace Integral.Short
open Mono Function
universe u

variable {A : Type u} (r : List A) {i j : ℕ}

abbrev T := S (Delta r)
def level (j : ℕ) : AddSubgroup (T r) := AddSubgroup.closure
    {v | ∃ t : List (Delta r), j ≤ (expand t).length ∧ mon t = v}

theorem mem {t : List (Delta r)} (h : j ≤ (expand t).length) : mon t ∈ level r j :=
  AddSubgroup.subset_closure ⟨t,h,rfl⟩

theorem lower (h : i ≤ j) : level r j ≤ level r i := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨t,g,rfl⟩
  exact mem _ (h.trans g)

theorem all (x : T r) : x ∈ level r 0 := by
  obtain ⟨v,rfl⟩ := word_surj [] [] x
  induction v with
  | zero => exact (level r 0).zero_mem
  | gen t => exact mem _ (Nat.zero_le _)
  | add _ _ h k => exact (level r 0).add_mem h k
  | neg _ h => exact (level r 0).neg_mem h

theorem product {x y : T r} (hx : x ∈ level r i) (hy : y ∈ level r j) :
    x*y ∈ level r (i+j) := by
  have H : level r i ≤ (level r (i+j)).comap (AddMonoidHom.mulRight y) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨t,k,rfl⟩
    have I : level r j ≤ (level r (i+j)).comap (AddMonoidHom.mulLeft (mon t)) := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨s,h,rfl⟩
      change mon t * mon s ∈ level r (i+j)
      have e : mon t * mon s = mon (t ++ s) := (map_mul (MonoidAlgebra.of ℤ _) _ _).symm
      rw [e]
      exact mem _ (by rw [expand_append,List.length_append]; exact Nat.add_le_add k h)
    exact I hy
  exact H hx

def ideal : TwoSidedIdeal (T r) :=
  TwoSidedIdeal.mk' (level r r.length) (level r r.length).zero_mem
    (fun h k => (level r r.length).add_mem h k) (fun h => (level r r.length).neg_mem h)
    (fun {x y} h => by
      have g := product r (all r x) (show y ∈ level r r.length from h)
      rw [Nat.zero_add] at g
      exact g)
    (fun {x y} h => by
      have g := product r (show x ∈ level r r.length from h) (all r y)
      rw [Nat.add_zero] at g
      exact g)

abbrev RingE := (ideal r).ringCon.Quotient
abbrev quot : T r →+* RingE r := (ideal r).ringCon.mk'
theorem onto : Surjective (quot r) := Quotient.mk''_surjective

theorem proj_zero (x : T r) : quot r x = 0 ↔ x ∈ level r r.length := by
  rw [← map_zero (quot r)]
  change (x : (ideal r).ringCon.Quotient) = ((0 : T r) : (ideal r).ringCon.Quotient) ↔ _
  rw [RingCon.eq]
  change x - 0 ∈ level r r.length ↔ _
  rw [sub_zero]

def filtration (j : ℕ) : AddSubgroup (RingE r) :=
  (level r j).map (quot r).toAddMonoidHom

theorem decreasing (h : i ≤ j) : filtration r j ≤ filtration r i := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,lower r h hx,rfl⟩

theorem start (x : RingE r) : x ∈ filtration r 0 := by
  obtain ⟨v,rfl⟩ := onto r x
  exact ⟨v,all r v,rfl⟩

theorem finish {x : RingE r} (h : x ∈ filtration r r.length) : x = 0 := by
  obtain ⟨v,hv,rfl⟩ := h
  exact (proj_zero r v).mpr hv

theorem filtered_product {x y : RingE r} (hx : x ∈ filtration r i) (hy : y ∈ filtration r j) :
    x*y ∈ filtration r (i+j) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a*b,product r ha hb,map_mul (quot r) _ _⟩

theorem difference (x : T r) :
    x - scalarPart (Delta r) x • (1 : T r) ∈ level r 1 := by
  obtain ⟨z,rfl⟩ := word_surj [] [] x
  induction z with
  | zero => simp only [val,map_zero,zero_smul,sub_zero]; exact (level r 1).zero_mem
  | gen t =>
    change mon t - scalarPart (Delta r) (mon t) • (1 : T r) ∈ level r 1
    rw [scalar_word]
    cases t with
    | nil =>
      have he : mon ([] : List (Delta r)) = 1 :=
        map_one (MonoidAlgebra.of ℤ (Presented [] []))
      rw [he,emptyValue,one_smul,sub_self]; exact (level r 1).zero_mem
    | cons a t =>
      rw [emptyValue,zero_smul,sub_zero]
      exact mem _ (Nat.le_trans (by simp) (expand_length (a::t)))
  | add a b i j =>
    simp only [val,map_add,add_smul,add_sub_add_comm]
    exact (level r 1).add_mem i j
  | neg a i =>
    simp only [val,map_neg,neg_smul]
    rw [neg_sub_neg,← neg_sub]
    exact (level r 1).neg_mem i

/-- Both actions on the jth successive quotient factor through the same integral scalar. -/
theorem layers (u : T r) {x : RingE r} (h : x ∈ filtration r j) :
    quot r u * x - scalarPart (Delta r) u • x ∈ filtration r (j+1) ∧
    x * quot r u - scalarPart (Delta r) u • x ∈ filtration r (j+1) := by
  have H : quot r u - scalarPart (Delta r) u • (1 : RingE r) ∈ filtration r 1 := by
    refine ⟨_,difference r u,?_⟩
    change quot r _ = _
    rw [map_sub,map_zsmul,map_one]
  have l := filtered_product r H h
  have k := filtered_product r h H
  rw [Nat.add_comm,sub_mul,smul_mul_assoc,one_mul] at l
  rw [mul_sub,mul_smul_comm,mul_one] at k
  exact ⟨l,k⟩

end Integral.Short
