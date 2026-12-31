import MonoTransfer
import MonoSides
noncomputable section
namespace FPH
open LinearMap Function
universe u

structure Space (R : Type u) [Ring R] where
  carrier : Type u
  [add : AddCommGroup carrier]
  [modR : Module R carrier]

attribute [instance] Space.add Space.modR
variable {R S : Type u} [Ring R] [Ring S]

/-- An operation on modules carrying admissible short exact sequences to short
exact sequences. Admissibility is required only on the quotient. -/
structure Transport (R S : Type u) [Ring R] [Ring S] where
  obj : ∀ (M : Type u) [AddCommGroup M] [Module R M], Space S
  adm : ∀ (M : Type u) [AddCommGroup M] [Module R M], Prop
  regular : adm R
  power : ∀ k : ℕ, adm (Fin k → R)
  syzygy : ∀ {M : Type u} [AddCommGroup M] [Module R M] {k : ℕ}
    (f : (Fin k → R) →ₗ[R] M), Surjective f → adm M → adm (ker f)
  zero : Subsingleton (obj (Fin 0 → R)).carrier
  exact : ∀ {L M N : Type u} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {i : L →ₗ[R] M} {p : M →ₗ[R] N}, Exact i p → adm N →
    ∃ (j : (obj L).carrier →ₗ[S] (obj M).carrier)
      (q : (obj M).carrier →ₗ[S] (obj N).carrier), Exact j q

theorem tail_exact (R : Type u) [Ring R] (k : ℕ) :
    ∃ (i : R →ₗ[R] (Fin (k+1) → R)) (p : (Fin (k+1) → R) →ₗ[R] (Fin k → R)), Exact i p := by
  let e := Fin.consLinearEquiv R (n:=k) (fun _ => R)
  let i := e.toLinearMap.comp (inl R R (Fin k → R))
  let p := (snd R R (Fin k → R)).comp e.symm.toLinearMap
  have ep (x y) : p (e (x,y)) = y := by
    change (e.symm (e (x,y))).2 = y
    rw [e.symm_apply_apply]
  refine ⟨i,p,fun a b h => congrArg Prod.fst (e.injective h),fun y => ⟨_,ep 0 y⟩,?_⟩
  intro z
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective z
  rw [ep]
  exact ⟨fun h => ⟨a,congrArg e (Prod.ext rfl h.symm)⟩,
    fun ⟨_,h⟩ => (congrArg Prod.snd (e.injective h)).symm⟩

namespace Transport
variable (T : Transport R S)
theorem powers {n : ℕ} (fp : FP S n (T.obj R).carrier) (k : ℕ) :
    FP S n (T.obj (Fin k → R)).carrier := by
  induction k with
  | zero =>
    haveI := T.zero
    exact retract_fp 0 0 (fun _ => Subsingleton.elim _ _) fp
  | succ k ih =>
    obtain ⟨_,_,ex⟩ := tail_exact R k
    obtain ⟨_,_,seq⟩ := T.exact ex (T.power k)
    exact extension seq _ fp ih

theorem preserves {n : ℕ} {M : Type u} [AddCommGroup M] [Module R M] (a : T.adm M)
    (base : FP S n (T.obj R).carrier) (fp : FP R n M) : FP S n (T.obj M).carrier := by
  induction n generalizing M with
  | zero =>
    haveI := finite_of_fp fp
    obtain ⟨k,f,hf⟩ := Module.Finite.exists_fin' R M
    have seq : Exact (ker f).subtype f :=
      ⟨Subtype.val_injective,hf,fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨z,e⟩ => e ▸ mem_ker.mp z.property⟩⟩
    obtain ⟨_,p,h⟩ := T.exact seq a
    haveI := finite_of_fp (T.powers base k)
    exact Module.Finite.of_surjective p h.onto
  | succ n ih =>
    haveI := finite_of_fp fp
    obtain ⟨k,f,hf⟩ := Module.Finite.exists_fin' R M
    have seq : Exact (ker f).subtype f :=
      ⟨Subtype.val_injective,hf,fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,fun ⟨z,e⟩ => e ▸ mem_ker.mp z.property⟩⟩
    obtain ⟨_,_,h⟩ := T.exact seq a
    exact cokernel h (ih (T.syzygy f hf a) (lower base) ((shift f hf n).mp fp)) (T.powers base k)
end Transport
end FPH
