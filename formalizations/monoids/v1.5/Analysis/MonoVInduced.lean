import MonoVBalance
noncomputable section
namespace Induced
open Finsupp Function
universe u

variable {K B I : Type u} [Ring K] [Ring B] (d : Frame B K I)
  {L M N : Type u} [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

def obj (M : Type u) [AddCommGroup M] [Module K M] : FPH.Space B where
  carrier := I →₀ M
  modR := Module.compHom _ (inducedRep d M)

abbrev Tensor (M : Type u) [AddCommGroup M] [Module K M] := (obj d M).carrier

def elementary (x : I →₀ K) (m : M) : Tensor d M := term x m

theorem act_elementary (a : B) (x : I →₀ K) (m : M) :
    a • elementary d x m = elementary d (d.act a x) m := induced_term _ _ _ _

def onMap (f : M →ₗ[K] N) : Tensor d M →ₗ[B] Tensor d N := by
  let t : (I →₀ M) →+ (I →₀ N) := Finsupp.mapRange.addMonoidHom f.toAddMonoidHom
  have ht (x : I →₀ K) (m : M) : t (term x m) = term x (f m) := by
    ext i
    exact map_smul f (x i) m
  have hs (i : I) (m : M) : t (single i m) = single i (f m) := mapRange_single (hf:=map_zero f)
  refine { t with map_smul' := ?_ }
  intro a z
  change t (induced d a z) = induced d a (t z)
  change I →₀ M at z
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | single i m => rw [induced_single,ht,hs,induced_single]

def coord (z : Tensor d M) : I →₀ M := z

theorem onMap_entry (f : M →ₗ[K] N) (z : I →₀ M) (i : I) : coord d (onMap d f z) i = f (z i) := rfl
theorem onMap_comp {P : Type u} [AddCommGroup P] [Module K P]
    (g : N →ₗ[K] P) (f : M →ₗ[K] N) :
    onMap d (g.comp f) = (onMap d g).comp (onMap d f) :=
  LinearMap.ext (fun _ => Finsupp.ext (fun _ => rfl))
theorem onMap_id : onMap d (LinearMap.id : M →ₗ[K] M) = LinearMap.id :=
  LinearMap.ext (fun _ => Finsupp.ext (fun _ => rfl))

theorem exact {i : L →ₗ[K] M} {p : M →ₗ[K] N} (h : FPH.Exact i p) :
    FPH.Exact (onMap d i) (onMap d p) := by
  refine ⟨mapRange_injective i (map_zero i) h.inj,mapRange_surjective p (map_zero p) h.onto,?_⟩
  intro z
  constructor
  · intro hz
    let s := invFun i
    have hs (a : M) (ha : p a = 0) : i (s a) = a := invFun_eq ((h.im _).mp ha)
    have h0 : s 0 = 0 := h.inj ((hs 0 (map_zero p)).trans (map_zero i).symm)
    refine ⟨mapRange s h0 z,Finsupp.ext (fun j => hs ((coord d z) j) ?_)⟩
    exact congrArg (fun w : I →₀ N => w j) hz
  · rintro ⟨l,rfl⟩
    exact Finsupp.ext (fun j => (h.im _).mpr ⟨(coord d l) j,rfl⟩)

def transport : FPH.Transport K B where
  obj := obj d
  adm := fun _ _ _ => True
  regular := trivial
  power := fun _ => trivial
  syzygy := fun _ _ _ => trivial
  zero := subsingleton_of_forall_eq (0 : I →₀ Fin 0 → K)
    (fun _ => Finsupp.ext (fun _ => Subsingleton.elim _ _))
  exact := fun h _ => ⟨_,_,exact d h⟩

theorem preserves {n : ℕ} (a : FPH.FP B n (Tensor d K)) (m : FPH.FP K n M) :
    FPH.FP B n (Tensor d M) := (transport d).preserves trivial a m

end Induced
