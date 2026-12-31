import MonoVIFrameBalance
import MonoVIFrameBorders
noncomputable section
namespace Integral.Short
open Mono Function Finsupp
universe u

variable {A : Type u} {r : List A} {j : ℕ}

def coeff (t : List (Delta r)) : T r →+ ℤ := applyAddHom (word [] [] t)

theorem coeff_self (t : List (Delta r)) : coeff t (mon t) = 1 :=
  Finsupp.single_eq_same

theorem coeff_lt {t : List (Delta r)} (ht : (expand t).length < j)
    {x : T r} (hx : x ∈ level r j) : coeff t x = 0 := by
  have H : level r j ≤ (coeff t).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨v,hv,rfl⟩
    change (Finsupp.single (word [] [] v) (1:ℤ)) (word [] [] t) = 0
    apply Finsupp.single_eq_of_ne
    intro e
    have := rel_free ((word_eq _ _).mp e)
    subst t
    omega
  exact H hx

theorem missing (h : ¬∃ t : List (Delta r), (expand t).length = j) :
    filtration r j = filtration r (j+1) := by
  apply le_antisymm _ (decreasing r (Nat.le_succ j))
  have g : level r j ≤ level r (j+1) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨t,ht,rfl⟩
    exact mem _ (Nat.lt_of_le_of_ne ht (fun e => h ⟨t,e.symm⟩))
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u,g hu,rfl⟩

theorem next_level {t : List (Delta r)} (ht : (expand t).length = j)
    (hj : j < r.length) {x : T r} (hx : x ∈ level r j) :
    x - coeff t x • mon t ∈ level r (j+1) := by
  let g : T r →+ T r := {
    toFun := fun v => v - coeff t v • mon t
    map_zero' := by rw [map_zero,zero_smul,sub_zero]
    map_add' := by intro a b; rw [map_add,add_smul,add_sub_add_comm]
  }
  have H : level r j ≤ (level r (j+1)).comap g := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨v,hv,rfl⟩
    change mon v - coeff t (mon v) • mon t ∈ level r (j+1)
    rcases Nat.eq_or_lt_of_le hv with e | e
    · have hvt : v = t := unique (e.symm.trans ht.symm) (by omega)
      rw [hvt,coeff_self,one_smul,sub_self]
      exact (level r _).zero_mem
    · rw [coeff_lt (j:=j+1) (by omega) (mem r e),zero_smul,sub_zero]
      exact mem r e
  exact H hx

theorem projected_mem (h : j ≤ r.length) (x : T r) :
    quot r x ∈ filtration r j ↔ x ∈ level r j := by
  constructor
  · rintro ⟨y,hy,e⟩
    change quot r y = quot r x at e
    have H := (proj_zero r (x-y)).mp (by rw [map_sub,e,sub_self])
    simpa only [sub_add_cancel] using (level r j).add_mem (lower r h H) hy
  · exact fun g => ⟨x,g,rfl⟩

theorem layer_unique {t : List (Delta r)} (ht : (expand t).length = j)
    (hj : j < r.length) {x : RingE r} (hx : x ∈ filtration r j) :
    ∃! n : ℤ, x - n • quot r (mon t) ∈ filtration r (j+1) := by
  obtain ⟨u,hu,rfl⟩ := hx
  have E (n : ℤ) :
      quot r u - n • quot r (mon t) ∈ filtration r (j+1) ↔
      u - n • mon t ∈ level r (j+1) := by
    rw [← map_zsmul,← map_sub,projected_mem hj]
  refine ⟨coeff t u,(E _).mpr (next_level ht hj hu),?_⟩
  intro n hn
  have h := coeff_lt (t:=t) (j:=j+1) (by omega) ((E n).mp hn)
  rw [map_sub,map_zsmul,coeff_self,smul_eq_mul,mul_one,sub_eq_zero] at h
  exact h.symm

theorem short_nonzero {t : List (Delta r)} (ht : (expand t).length < r.length) :
    quot r (mon t) ≠ 0 := by
  intro h
  have g := coeff_lt ht ((proj_zero r _).mp h)
  rw [coeff_self] at g
  exact one_ne_zero g

end Integral.Short
