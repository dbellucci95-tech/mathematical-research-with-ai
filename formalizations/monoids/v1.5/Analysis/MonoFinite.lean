import Mathlib.Algebra.EuclideanDomain.Int
import MonoConormal
import Mathlib.RingTheory.PrincipalIdealDomain
noncomputable section
namespace Integral
open Mono Function
universe u
variable {A K M : Type u} [Ring K] [AddCommGroup M] [Module K M] {x y : List A}

theorem fp_noetherian [IsNoetherianRing K] [Module.Finite K M] (n : ℕ) :
    FPH.FP K n M := by
  induction n generalizing M with
  | zero => exact (inferInstance : Module.Finite K M)
  | succ n ih =>
    obtain ⟨k,f,hf⟩ := Module.Finite.exists_fin' K M
    haveI := isNoetherian_of_isNoetherianRing_of_finite K (Fin k → K)
    exact FPH.succ_of f hf (ih (M:=LinearMap.ker f))

theorem finite_monoid (x y : List A) [Finite (Presented x y)] : Ordinary x y := by
  haveI : Finite (Presented x y)ᵐᵒᵖ := Finite.of_surjective MulOpposite.op MulOpposite.op_surjective
  haveI : Finite (Pairs x y) := inferInstance
  haveI : Module.Finite ℤ (E x y) :=
    (inferInstance : Module.Finite ℤ (Pairs x y →₀ ℤ))
  haveI : IsNoetherianRing (E x y) := isNoetherian_of_tower ℤ
    (isNoetherian_of_isNoetherianRing_of_finite ℤ (E x y))
  haveI : Module.Finite ℤ (R x y) :=
    (inferInstance : Module.Finite ℤ (Presented x y →₀ ℤ))
  haveI := Module.Finite.of_restrictScalars_finite ℤ (E x y) (R x y)
  exact fp_noetherian

theorem equal_length [Subsingleton A] (l t : List A) (h : l.length = t.length) : l = t := by
  induction l generalizing t with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons a l ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      rw [Subsingleton.elim a b,ih t (Nat.succ.inj h)]

theorem finite_reps [Subsingleton A] {l t : List A} (h : Rel x y l t) (k : t.length < l.length)
    (w : List A) : ∃ v, Rel x y w v ∧ v.length < l.length := by
  by_cases b : w.length < l.length
  · exact ⟨w,.same _,b⟩
  have a : w.take l.length = l := equal_length _ _ (by rw [List.length_take,min_eq_left (by omega)])
  have j := rel_product h (Rel.same (w.drop l.length))
  have e : l ++ w.drop l.length = w := by simpa only [a] using List.take_append_drop l.length w
  rw [e] at j
  obtain ⟨v,hv,m⟩ := finite_reps h k (t ++ w.drop l.length)
  exact ⟨v,j.chain hv,m⟩
termination_by w.length
decreasing_by rw [List.length_append,List.length_drop]; omega

theorem finite_unary [Subsingleton A] {l t : List A} (h : Rel x y l t) (k : t.length < l.length) :
    Finite (Presented x y) := by
  let f (i : Fin l.length) := word x y (l.take i.val)
  apply Finite.of_surjective f
  intro u
  obtain ⟨w,rfl⟩ := word_onto x y u
  obtain ⟨v,hv,m⟩ := finite_reps h k w
  refine ⟨⟨v.length,m⟩,?_⟩
  have e := equal_length (l.take v.length) v (by rw [List.length_take,min_eq_left m.le])
  exact (congrArg (word x y) e).trans ((word_eq x y).mpr hv.flip)

theorem one_generator [Subsingleton A] (hA : Listed A) (x y : List A) : Ordinary x y := by
  have h : Rel x y x y := by simpa using Rel.step (x:=x) (y:=y) [] []
  rcases lt_trichotomy x.length y.length with k|k|k
  · haveI := finite_unary h.flip k
    exact finite_monoid x y
  · rw [equal_length _ _ k]
    exact ordinary_of_free (free_resolution hA y)
  · haveI := finite_unary h k
    exact finite_monoid x y
end Integral
