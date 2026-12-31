import MonoResolution
noncomputable section
namespace FPH
open Function LinearMap
universe u
variable {R A B C P : Type u} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup P] [Module R P]
  {i : A →ₗ[R] B} {p : B →ₗ[R] C}

theorem composite_sequence (h : Exact i p) (f : P →ₗ[R] B) (hf : Surjective f) :
    ∃ (j : ker f →ₗ[R] ker (p.comp f)) (q : ker (p.comp f) →ₗ[R] A), Exact j q := by
  let j := (ker f).subtype.codRestrict (ker (p.comp f)) (by
    intro z
    change p (f z.val) = 0
    rw [mem_ker.mp z.property,map_zero])
  choose a ha using fun z : ker (p.comp f) => (h.im (f z.val)).mp z.property
  let q : ker (p.comp f) →ₗ[R] A := {
    toFun := a
    map_add' := by
      intro b c
      apply h.inj
      rw [ha,map_add,ha,ha]
      exact map_add f _ _
    map_smul' := by
      intro r b
      apply h.inj
      rw [ha,RingHom.id_apply,map_smul,ha]
      exact map_smul f _ _
  }
  refine ⟨j,q,fun _ _ H => Subtype.ext (congrArg (fun z : ker (p.comp f) => z.val) H),?_,?_⟩
  · intro z
    obtain ⟨b,hb⟩ := hf (i z)
    refine ⟨⟨b,(h.im _).mpr ⟨z,hb.symm⟩⟩,h.inj ?_⟩
    exact (ha _).trans hb
  · intro b
    constructor
    · intro H
      exact ⟨⟨b.val,(ha b).symm.trans ((congrArg i H).trans (map_zero _))⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      exact h.inj ((ha _).trans ((mem_ker.mp z.property).trans (map_zero i).symm))

theorem cokernel (h : Exact i p) {n : ℕ} (a : FP R n A)
    (b : FP R (n+1) B) : FP R (n+1) C := by
  rw [FP] at b
  obtain ⟨P,_,_,_,_,f,hf,k⟩ := b
  obtain ⟨_,_,ex⟩ := composite_sequence h f hf
  exact succ_of (p.comp f) (h.onto.comp hf) (extension ex n k a)

theorem kernel (h : Exact i p) {n : ℕ} (b : FP R n B)
    (c : FP R (n+1) C) : FP R n A := by
  haveI := finite_of_fp b
  obtain ⟨m,f,hf⟩ := Module.Finite.exists_fin' R B
  obtain ⟨_,q,ex⟩ := composite_sequence h f hf
  have e := (shift (p.comp f) (h.onto.comp hf) n).mp c
  cases n with
  | zero =>
    haveI := finite_of_fp e
    exact Module.Finite.of_surjective q ex.onto
  | succ n => exact cokernel ex ((shift f hf n).mp b) e

theorem all_two_of_three (h : Exact i p) :
    (All R A → All R B → All R C) ∧ (All R B → All R C → All R A) ∧
    (All R A → All R C → All R B) :=
  ⟨fun a b n => lower (cokernel h (a n) (b _)),fun b c n => kernel h (b n) (c _),
    fun a c n => extension h n (a n) (c n)⟩
end FPH
