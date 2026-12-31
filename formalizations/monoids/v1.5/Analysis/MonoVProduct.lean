import MonoVSplit
import MonoVExterior
noncomputable section
namespace Exterior
open TensorProduct Function LinearMap
universe u

variable {B C D : Type u} [Ring B] [Ring C] [Ring D]
  (e : B ⊗[ℤ] C ≃ₐ[ℤ] D)
  {M N L : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  (P : Type u) [AddCommGroup P]

def zact {X Y X' Y' : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
    [AddCommGroup Y'] (f : X →ₗ[ℤ] X') (g : Y →ₗ[ℤ] Y') :
    Prod e X Y →ₗ[ℤ] Prod e X' Y' := TensorProduct.map f g

theorem zact_pure {X Y X' Y' : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
    [AddCommGroup Y'] (f : X →ₗ[ℤ] X') (g : Y →ₗ[ℤ] Y') (a : X) (b : Y) :
    zact e f g (pure e a b) = pure e (f a) (g b) := rfl

theorem add_pure (a b : M) (y : N) : pure e (a+b) y = pure e a y + pure e b y := add_tmul _ _ _
theorem pure_add (a : M) (b c : N) : pure e a (b+c) = pure e a b + pure e a c := tmul_add _ _ _

section
variable [Module B M] [Module B N] [Module B L] [Module C P]
theorem left_exact {i : L →ₗ[B] M} {p : M →ₗ[B] N} (h : FPH.Exact i p)
    [Module.Projective ℤ N] :
    FPH.Exact (act e i (LinearMap.id : P →ₗ[C] P)) (act e p LinearMap.id) := by
  obtain ⟨t,s,ti,ps,dc⟩ := FPH.zsplit h
  apply FPH.exact_of_zsplit (zact e t LinearMap.id) (zact e s LinearMap.id)
  · intro a
    induction a using induction e with
    | hz => rw [map_zero,map_zero]
    | ha _ _ x y => rw [map_add,map_add,x,y]
    | ht l b => rw [act_pure,zact_pure,ti,id_apply,id_apply]
  · intro a
    induction a using induction e with
    | hz => rw [map_zero,map_zero]
    | ha _ _ x y => rw [map_add,map_add,x,y]
    | ht l b => rw [zact_pure,act_pure,ps,id_apply,id_apply]
  · intro a
    induction a using induction e with
    | hz => rw [map_zero,map_zero,map_zero,map_zero,add_zero]
    | ha _ _ x y => rw [map_add,map_add,map_add,map_add,add_add_add_comm,x,y]
    | ht l b => simp only [act_pure,zact_pure,id_apply,← add_pure,dc]

def leftTransport [Module.Free ℤ B] : FPH.Transport B D where
  obj := fun M _ _ => { carrier := Prod e M P }
  adm := fun M _ _ => Module.Projective ℤ M
  regular := inferInstanceAs (Module.Projective ℤ B)
  power := fun k => inferInstanceAs (Module.Projective ℤ (Fin k → B))
  syzygy := FPH.zker
  zero := by
    change Subsingleton (Prod e (Fin 0 → B) P)
    refine subsingleton_of_forall_eq 0 ?_
    intro z
    induction z using induction e with
    | hz => rfl
    | ha _ _ i j => rw [i,j,add_zero]
    | ht x y => rw [Subsingleton.elim x 0]; exact zero_tmul _ _
  exact := by
    intro L M N _ _ _ _ _ _ i p h a
    haveI : Module.Projective ℤ N := a
    exact ⟨_,_,left_exact e P h⟩
end

section
variable [Module C M] [Module C N] [Module C L] [Module B P]
theorem right_exact {i : L →ₗ[C] M} {p : M →ₗ[C] N} (h : FPH.Exact i p)
    [Module.Projective ℤ N] :
    FPH.Exact (act e (LinearMap.id : P →ₗ[B] P) i) (act e LinearMap.id p) := by
  obtain ⟨t,s,ti,ps,dc⟩ := FPH.zsplit h
  apply FPH.exact_of_zsplit (zact e LinearMap.id t) (zact e LinearMap.id s)
  · intro a
    induction a using induction e with
    | hz => rw [map_zero,map_zero]
    | ha _ _ x y => rw [map_add,map_add,x,y]
    | ht l b => rw [act_pure,zact_pure,ti,id_apply,id_apply]
  · intro a
    induction a using induction e with
    | hz => rw [map_zero,map_zero]
    | ha _ _ x y => rw [map_add,map_add,x,y]
    | ht l b => rw [zact_pure,act_pure,ps,id_apply,id_apply]
  · intro a
    induction a using induction e with
    | hz => rw [map_zero,map_zero,map_zero,map_zero,add_zero]
    | ha _ _ x y => rw [map_add,map_add,map_add,map_add,add_add_add_comm,x,y]
    | ht l b => simp only [act_pure,zact_pure,id_apply,← pure_add,dc]

def rightTransport [Module.Free ℤ C] : FPH.Transport C D where
  obj := fun M _ _ => { carrier := Prod e P M }
  adm := fun M _ _ => Module.Projective ℤ M
  regular := inferInstanceAs (Module.Projective ℤ C)
  power := fun k => inferInstanceAs (Module.Projective ℤ (Fin k → C))
  syzygy := FPH.zker
  zero := by
    change Subsingleton (Prod e P (Fin 0 → C))
    refine subsingleton_of_forall_eq 0 ?_
    intro z
    induction z using induction e with
    | hz => rfl
    | ha _ _ i j => rw [i,j,add_zero]
    | ht x y => rw [Subsingleton.elim y 0]; exact tmul_zero _ _
  exact := by
    intro L M N _ _ _ _ _ _ i p h a
    haveI : Module.Projective ℤ N := a
    exact ⟨_,_,right_exact e P h⟩
end

end Exterior
