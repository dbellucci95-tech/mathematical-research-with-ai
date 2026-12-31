import MonoVTransport
noncomputable section
namespace Induced
open Finsupp Function
universe u v
variable {K B I : Type u} [Ring K] [Ring B]
  {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- The pure tensor pairing for a right-free module with basis I. -/
def term (x : I →₀ K) : M →+ (I →₀ M) where
  toFun m := mapRange (fun k : K => k • m) (zero_smul _ _) x
  map_zero' := by ext i; exact smul_zero _
  map_add' := by intro a b; ext i; exact smul_add _ _ _

theorem term_apply (x : I →₀ K) (m : M) (i : I) : term x m i = x i • m := rfl
theorem term_single (i : I) (k : K) (m : M) :
    term (single i k) m = single i (k • m) := mapRange_single (hf:=zero_smul _ m)
theorem term_add (x y : I →₀ K) (m : M) : term (x+y) m = term x m + term y m := by
  ext i
  exact add_smul (x i) (y i) m
theorem term_zero (m : M) : term (0 : I →₀ K) m = 0 := by
  ext i
  exact zero_smul _ _
theorem balanced (x : I →₀ K) (k : K) (m : M) :
    term (term x k) m = term x (k • m) := by
  ext i
  exact mul_smul (x i) k m
theorem right_one (x : I →₀ K) : term x (1 : K) = x := by
  ext i
  exact mul_one _

/-- All additive targets. The right action is coordinatewise multiplication. -/
theorem universal {Z : Type v} [AddCommGroup Z]
    (b : (I →₀ K) →+ M →+ Z) (hb : ∀ x (k : K) m, b (term x k) m = b x (k • m)) :
    ∃! l : (I →₀ M) →+ Z, ∀ x m, l (term x m) = b x m := by
  let l := Finsupp.liftAddHom (fun i : I => b (single i 1))
  refine ⟨l,?_,?_⟩
  · intro x m
    induction x using Finsupp.induction_linear with
    | zero => rw [term_zero,map_zero,map_zero]; rfl
    | add x y i j => rw [term_add,map_add,map_add,i,j]; rfl
    | single i k =>
      rw [term_single]
      unfold l
      rw [liftAddHom_apply_single,← hb,term_single,smul_eq_mul,one_mul]
  · intro g hg
    apply AddMonoidHom.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add x y i j => rw [map_add,map_add,i,j]
    | single i m =>
      have h := hg (single i 1) m
      rw [term_single,one_smul] at h
      rw [h]
      unfold l; rw [liftAddHom_apply_single]

/-- A left B-action on a right K-free module preserving right multiplication. -/
structure Frame (B K I : Type u) [Ring K] [Ring B] where
  act : B →+* Module.End ℤ (I →₀ K)
  comm : ∀ a x (k : K), act a (term x k) = term (act a x) k

variable (d : Frame B K I)

def induced (a : B) : (I →₀ M) →+ (I →₀ M) :=
  Finsupp.liftAddHom (fun i => term (d.act a (single i 1)))

theorem induced_single (a : B) (i : I) (m : M) :
    induced d a (single i m) = term (d.act a (single i 1)) m := liftAddHom_apply_single _ _ _

theorem induced_term (a : B) (x : I →₀ K) (m : M) :
    induced d a (term x m) = term (d.act a x) m := by
  induction x using Finsupp.induction_linear with
  | zero => rw [term_zero,map_zero,map_zero,term_zero]
  | add x y i j => rw [term_add,map_add,i,j,map_add,term_add]
  | single i k =>
    rw [term_single,induced_single,← balanced,← d.comm,term_single,smul_eq_mul,one_mul]

def inducedRep (M : Type u) [AddCommGroup M] [Module K M] :
    B →+* Module.End ℤ (I →₀ M) where
  toFun a := (induced d a).toIntLinearMap
  map_zero' := by
    apply LinearMap.ext
    intro v
    change induced d 0 v = 0
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero]
    | add _ _ h k => rw [map_add,h,k,add_zero]
    | single i m => rw [induced_single,map_zero,LinearMap.zero_apply,term_zero]
  map_one' := by
    apply LinearMap.ext
    intro v
    change induced d 1 v = v
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero]
    | add _ _ h k => rw [map_add,h,k]
    | single i m => rw [induced_single,map_one,Module.End.one_apply,term_single,one_smul]
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro v
    change induced d (a+b) v = induced d a v + induced d b v
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero,map_zero,add_zero]
    | add _ _ h k => rw [map_add,h,k,map_add,map_add,add_add_add_comm]
    | single i m => rw [induced_single,induced_single,induced_single,map_add,LinearMap.add_apply,term_add]
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro v
    change induced d (a*b) v = induced d a (induced d b v)
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero,map_zero]
    | add _ _ h k => rw [map_add,h,k,map_add,map_add]
    | single i m => rw [induced_single,induced_single,induced_term,map_mul,Module.End.mul_apply]
end Induced
