import MonoTransferSpec
noncomputable section
namespace Integral
open Mono Function
universe u
variable {A : Type u} {x y r : List A} {a b : List (Delta r)}

theorem quotient_finite (hA : Listed A) (enc : Encodes x y r a b) :
    Module.Finite (E x y) (Q x y r) := by
  haveI := FPH.finite_of_fp ((finite_shift x y hA 0).mp (finite_two x y hA))
  exact Module.Finite.of_surjective _ (comparison_exact enc.2.1 enc.1.1).onto

theorem finite_compression_iff (hA : Listed A) (enc : Encodes x y r a b) (s : ℕ)
    (g : FPH.FP (E x y) s (G x y r)) :
    BFin x y (s+2) ↔ FPH.FP (E x y) s (Q x y r) := by
  refine ⟨fun h => ?_,compression_step hA enc s g⟩
  cases s with
  | zero => exact quotient_finite hA enc
  | succ n =>
    exact FPH.cokernel (comparison_exact enc.2.1 enc.1.1) (FPH.lower g) ((finite_shift x y hA _).mp h)

theorem empty_iff (hA : Listed A) (enc : Encodes x y r a b)
    (ne : first a b ≠ second a b) (e : first a b = [] ∨ second a b = []) (s : ℕ) :
    BFin x y (s+2) ↔ FPH.FP (E x y) s (Q x y r) := by
  obtain ⟨fin,proj⟩ := graph_projective enc.2.1 enc.1.1 (empty_side_regular enc ne e)
  exact finite_compression_iff hA enc s (FPH.proj_all s)

theorem finite_transfer_of (outerBound : PositiveOuter.{u}) (transport : PositiveQuotient.{u}) :
    FiniteTransfer.{u} := by
  intro A hA x y r a b enc ne s h
  cases s with
  | zero => exact finite_two x y hA
  | succ n =>
    have c := (finite_shift _ _ (used_listed a b) (n+1)).mp h
    have q := transport hA x y r a b enc ne n c
    by_cases e : first a b = [] ∨ second a b = []
    · exact empty_compression hA enc ne e _ q
    · exact compression_step hA enc _ (outerBound hA x y r a b enc ne
        (fun h => e (.inl h)) (fun h => e (.inr h)) n c) q

theorem infinite_transfer_of (h : FiniteTransfer.{u}) : ShortTransfer.{u} (@Ordinary) := by
  intro A hA x y r a b enc ne c n
  exact FPH.lower (FPH.lower (h hA x y r a b enc ne n (c _)))

theorem transfer_of (h : ShortTransfer.{u} (@Ordinary)) : Mono.TransferObligation.{u} := by
  intro A hA x y r a b enc ne _ _ _ c
  exact free_of_ordinary (h hA x y r a b enc ne (ordinary_of_free c))

theorem base_of (special : SpecialRest.{u}) (inc : IncompressibleRest.{u}) :
    BaseObligation.{u} := by
  intro A hA x y b _ _
  apply free_of_ordinary
  by_cases a : Subsingleton A
  · exact one_generator hA x y
  by_cases f : Finite (Presented x y)
  · exact finite_monoid x y
  by_cases m : MarkedPair x y
  · obtain ⟨i,p,s,w,hp,hs,hw,side,sep⟩ := m
    exact marked hA hp hs hw side sep
  have j : Unresolved x y := ⟨b,a,f,m⟩
  apply (infinite_shift x y hA).mpr
  intro n
  apply FPH.lower
  by_cases e : x = [] ∨ y = []
  · exact special hA x y j e n
  · exact inc hA x y j (fun h => e (.inl h)) (fun h => e (.inr h))
      (b.2.1.elim (fun h => (e (.inl h)).elim) (fun k => k.resolve_left (fun h => e (.inr h)))) n

theorem reduction_four (o : PositiveOuter.{u}) (t : PositiveQuotient.{u})
    (s : SpecialRest.{u}) (i : IncompressibleRest.{u}) :
    Mono.Goal.{u} ∧ Main.{u} := by
  have H : Mono.Goal.{u} := Mono.reduction (base_of s i)
    (transfer_of (infinite_transfer_of (finite_transfer_of o t)))
  exact ⟨H,main_equivalence.mp H⟩
end Integral
