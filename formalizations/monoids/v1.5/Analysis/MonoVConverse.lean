import MonoVBridge
noncomputable section
namespace Integral
open FPH Function LinearMap Mono
universe u

variable {A : Type u} {x y r : List A} {a b : List (Delta r)}

def LocalComparisons (x y r : List A) (a b : List (Delta r)) :=
  Middle x y r (first a b) (second a b) ∧
  (first a b ≠ [] → second a b ≠ [] → Sides x y r (first a b) (second a b))

theorem local_bounds (enc : Encodes x y r a b) (ne : first a b ≠ second a b)
    (h : LocalComparisons x y r a b) {n : ℕ} (fp : CFin (first a b) (second a b) n) :
    FP (R x y) (n+1) (UL x y r) ∧ FP (R x y)ᵐᵒᵖ (n+1) (VR x y r) := by
  by_cases e : first a b = [] ∨ second a b = []
  · obtain ⟨⟨⟨l,k⟩,_⟩,⟨⟨w,j⟩,_⟩⟩ := empty_outer enc ne e
    exact ⟨FPH.proj_all _,FPH.proj_all _⟩
  · exact simultaneous (h.2 (fun z => e (.inl z)) (fun z => e (.inr z))) fp

theorem local_aux (enc : Encodes x y r a b) (ne : first a b ≠ second a b)
    (h : LocalComparisons x y r a b) {n : ℕ} (fp : CFin (first a b) (second a b) n) :
    FP (E x y) n (G x y r) ∧ FP (E x y) n (UV x y r) := by
  obtain ⟨l,w⟩ := local_bounds enc ne h fp
  exact ⟨outer_of_ideals enc ne l w,lower (idealsFP l w)⟩

theorem conormal_iff (enc : Encodes x y r a b) (ne : first a b ≠ second a b)
    (h : LocalComparisons x y r a b) (n : ℕ) :
    CFin x y n ↔ CFin (first a b) (second a b) n := by
  have ex := comparison_exact enc.2.1 enc.1.1
  constructor
  · intro fp
    induction n with
    | zero => exact (finite_shift _ _ (used_listed a b) 0).mp (finite_two _ _ (used_listed a b))
    | succ n ih =>
      obtain ⟨g,u⟩ := local_aux enc ne h (ih (lower fp))
      exact comparison_backward h.1 u (cokernel ex g fp)
  · intro fp
    obtain ⟨g,u⟩ := local_aux enc ne h fp
    exact extension ex _ g (comparison_forward h.1 u fp)

theorem compression_iff (hA : Listed A) (enc : Encodes x y r a b) (ne : first a b ≠ second a b)
    (h : LocalComparisons x y r a b) (n : ℕ) :
    BFin x y n ↔ BFin (first a b) (second a b) n := by
  have v := finite_two x y hA
  have w := finite_two (first a b) (second a b) (used_listed a b)
  match n with
  | 0 => exact ⟨fun _ => lower (lower w),fun _ => lower (lower v)⟩
  | 1 => exact ⟨fun _ => lower w,fun _ => lower v⟩
  | n+2 =>
    exact (finite_shift x y hA n).trans ((conormal_iff enc ne h n).trans
      (finite_shift _ _ (used_listed a b) n).symm)

theorem compression_infinity (hA : Listed A) (enc : Encodes x y r a b)
    (ne : first a b ≠ second a b) (h : LocalComparisons x y r a b) :
    Ordinary x y ↔ Ordinary (first a b) (second a b) :=
  ⟨fun s n => (compression_iff hA enc ne h n).mp (s n),
    fun s n => (compression_iff hA enc ne h n).mpr (s n)⟩

theorem compatible_compression (hA : Listed A) (enc : Encodes x y r a b)
    (ne : first a b ≠ second a b) (h : LocalComparisons x y r a b) :
    Resolution (E x y) (R x y) ↔
      Resolution (E (first a b) (second a b)) (R (first a b) (second a b)) :=
  all_iff_resolution.symm.trans ((compression_infinity hA enc ne h).trans all_iff_resolution)
end Integral
