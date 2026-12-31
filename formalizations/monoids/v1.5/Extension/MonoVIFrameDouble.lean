import MonoVIFrameLayers

/-! The two-layer ring of a double-letter seal. -/
noncomputable section
namespace Integral.Short.Double
open Mono
universe u

variable {A : Type u} (a : A)
abbrev rr := [a,a]
def letter : Delta (rr a) := ⟨[a],by
  refine ⟨by simp,⟨[a],rfl⟩,?_⟩
  intro u ne _ h
  exact h.eq_of_length_le (List.length_pos_iff.mpr ne)⟩

def e : RingE (rr a) := quot (rr a) (mon [letter a])

theorem nonzero : e a ≠ 0 := short_nonzero (by change 1 < 2; decide)

theorem square : e a * e a = 0 := by
  have H : e a ∈ filtration (rr a) 1 :=
    ⟨mon [letter a],mem _ (by change 1 ≤ 1; decide),rfl⟩
  exact finish _ (filtered_product _ H H)

theorem normal (x : RingE (rr a)) :
    ∃! c : ℤ × ℤ, x = c.1 • (1 : RingE (rr a)) + c.2 • e a := by
  have h0 : (expand ([] : List (Delta (rr a)))).length = 0 := rfl
  have h1 : (expand [letter a]).length = 1 := rfl
  have unit : quot (rr a) (mon []) = 1 := by
    have H : mon ([] : List (Delta (rr a))) = 1 := map_one (MonoidAlgebra.of ℤ _)
    rw [H,map_one]
  obtain ⟨n,hn,un⟩ := layer_unique h0 (by simp [rr]) (start (rr a) x)
  rw [unit] at hn un
  obtain ⟨m,hm,um⟩ := layer_unique h1 (by simp [rr]) hn
  have eq : x - n • (1 : RingE (rr a)) = m • e a :=
    sub_eq_zero.mp (finish _ hm)
  refine ⟨(n,m),?_,?_⟩
  · exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)
  · rintro ⟨p,q⟩ h
    change x = p • (1 : RingE (rr a)) + q • e a at h
    have hp : p = n := by
      apply un
      rw [h,add_sub_cancel_left]
      exact (filtration (rr a) 1).zsmul_mem
        (show e a ∈ filtration (rr a) 1 from ⟨mon [letter a],mem _ (by rw [h1]),rfl⟩) q
    subst p
    have hq : q = m := by
      apply um
      rw [h,add_sub_cancel_left]
      change q • e a - q • e a ∈ filtration (rr a) 2
      rw [sub_self]
      exact (filtration _ _).zero_mem
    exact Prod.ext rfl hq
end Integral.Short.Double
