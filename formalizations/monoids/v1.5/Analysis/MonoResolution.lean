import MonoFP
noncomputable section
namespace FPH
open LinearMap Function
universe u
variable {R A B C P Q : Type u} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

def restrictKer (e : A →ₗ[R] B) (d : C →ₗ[R] A) (ex : ∀ a, e a = 0 ↔ ∃ z, d z = a) :
    C →ₗ[R] ker e := d.codRestrict _ (fun z => (ex _).mpr ⟨z,rfl⟩)

theorem restrictOnto (e : A →ₗ[R] B) (d : C →ₗ[R] A) (ex : ∀ a, e a = 0 ↔ ∃ z, d z = a) :
    Surjective (restrictKer e d ex) := by
  intro a
  obtain ⟨z,hz⟩ := (ex a.val).mp a.property
  exact ⟨z,Subtype.ext hz⟩

theorem two_shift [Module.Finite R A] [Module.Projective R A] [Module.Finite R C]
    [Module.Projective R C] (e : A →ₗ[R] B) (d : C →ₗ[R] A) (he : Surjective e)
    (ex : ∀ a, e a = 0 ↔ ∃ z, d z = a) (n : ℕ) :
    FP R (n+2) B ↔ FP R n (ker d) := by
  rw [shift e he, shift _ (restrictOnto e d ex)]
  have heq : ker (restrictKer e d ex) = ker d := by
    ext x
    exact ⟨fun h => congrArg Subtype.val (mem_ker.mp h), fun h => Subtype.ext (mem_ker.mp h)⟩
  rw [heq]

theorem finite_from_chain (n : ℕ) {M : Type u} [AddCommGroup M] [Module R M]
    (T : ℕ → Type u) [∀ i, AddCommGroup (T i)] [∀ i, Module R (T i)]
    (fin : ∀ i, Module.Finite R (T i)) (free : ∀ i, Module.Free R (T i))
    (e : T 0 →ₗ[R] M) (d : ∀ i : ℕ, T (i+1) →ₗ[R] T i)
    (surj : Surjective e) (fst : ∀ x, e x = 0 ↔ ∃ y, d 0 y = x)
    (next : ∀ i x, d i x = 0 ↔ ∃ y, d (i+1) y = x) : FP R n M := by
  induction n generalizing T M with
  | zero =>
    haveI := fin 0
    exact Module.Finite.of_surjective e surj
  | succ n ih =>
    haveI := fin 0
    haveI := free 0
    apply succ_of e surj
    apply ih (fun i => T (i+1)) (fun i => fin _) (fun i => free _)
      (restrictKer e _ fst) (fun i => d (i+1)) (restrictOnto e _ fst) _ (fun i => next (i+1))
    intro x
    exact Iff.trans ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩ (next 0 x)

structure Stage (R : Type u) [Ring R] where
  M : Type u
  [add : AddCommGroup M]
  [modR : Module R M]
  allfp : All R M

attribute [instance] Stage.add Stage.modR

namespace Stage
variable (s : Stage R)
theorem cover : ∃ n : ℕ, ∃ f : (Fin n → R) →ₗ[R] s.M, Surjective f := by
  haveI := finite_of_fp (s.allfp 0)
  exact Module.Finite.exists_fin' R s.M

abbrev rank := s.cover.choose
abbrev source := Fin s.rank → R
def f : s.source →ₗ[R] s.M := s.cover.choose_spec.choose
theorem onto : Surjective s.f := s.cover.choose_spec.choose_spec
def next : Stage R where
  M := ker s.f
  allfp := fun n => (shift s.f s.onto n).mp (s.allfp _)

def tower : ℕ → Stage R
  | 0 => s
  | k+1 => (tower k).next

def diff (n : ℕ) : (s.tower (n+1)).source →ₗ[R] (s.tower n).source :=
  (ker (s.tower n).f).subtype.comp (s.tower n).next.f

theorem at_step (n : ℕ) (x : (s.tower n).source) :
    (s.tower n).f x = 0 ↔ ∃ y, s.diff n y = x := by
  constructor
  · intro hx
    obtain ⟨y,e⟩ := (s.tower n).next.onto ⟨x,hx⟩
    exact ⟨y, congrArg (ker (s.tower n).f).subtype e⟩
  · rintro ⟨y,rfl⟩
    exact ((s.tower n).next.f y).property

theorem chain : Resolution R s.M := by
  refine ⟨fun i => (s.tower i).source,fun _ => inferInstance,fun _ => inferInstance,
    fun _ => inferInstance,fun _ => inferInstance,s.f,s.diff,s.onto,s.at_step 0,?_⟩
  intro i x
  rw [← s.at_step (i+1)]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg (ker (s.tower i).f).subtype h⟩
end Stage

theorem all_iff_resolution : All R A ↔ Resolution R A := by
  constructor
  · intro h
    exact Stage.chain (R:=R) ⟨A,h⟩
  · rintro ⟨P,_,_,fin,free,e,d,h,g,k⟩ n
    exact finite_from_chain n P fin free e d h g k
end FPH
