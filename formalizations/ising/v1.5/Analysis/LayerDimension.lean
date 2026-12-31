import SpectralCount
import LayerOperationalSpec
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ}

def oddSpace (n : ℕ) : Submodule ℝ (X n → ℝ) where
  carrier := {f | ∀ x, f (reflect x) = -f x}
  zero_mem' := fun _ => (neg_zero).symm
  add_mem' := by
    intro f g hf hg x
    simp only [Pi.add_apply,hf x,hg x,neg_add]
  smul_mem' := by
    intro a f hf x
    simp only [Pi.smul_apply,hf x,smul_neg]

abbrev E (n : ℕ) := ↥(evenSpace n)
abbrev O (n : ℕ) := ↥(oddSpace n)
abbrev V (n : ℕ) := X n → ℝ
abbrev End (α : Type) [AddCommGroup α] [Module ℝ α] := Module.End ℝ α
abbrev Blocks (n : ℕ) := End (E n) × End (O n)
abbrev Square (n : ℕ) := Matrix (X n) (X n) ℝ

def parity (n : ℕ) : V n ≃ₗ[ℝ] E n × O n where
  toFun f := (⟨fun x => (f x + f (reflect x))/2, fun x => by simp [add_comm]⟩,
              ⟨fun x => (f x - f (reflect x))/2, fun x => by simp only [refl_refl];ring⟩)
  invFun v := v.1.val + v.2.val
  left_inv f := by funext x; simp only [Pi.add_apply]; ring
  right_inv v := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x <;>
      simp only [Pi.add_apply,v.1.property x,v.2.property x] <;> ring
  map_add' f g := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x <;>
      simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,Pi.add_apply] <;> ring
  map_smul' a f := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x <;>
      simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,
        Pi.smul_apply,smul_eq_mul] <;> ring

theorem odd_dimension (hn : 6 ≤ n) : Module.finrank ℝ (oddSpace n) = 2^n-dplus n := by
  have t := (parity n).finrank_eq
  rw [Module.finrank_prod,Module.finrank_pi,even_dimension hn] at t
  have e : Fintype.card (X n) = 2^n := by simp [X,Fintype.card_fun]
  rw [e] at t
  change 2^n = dplus n + Module.finrank ℝ (oddSpace n) at t
  rw [t,Nat.add_sub_cancel_left]

def assemble (n : ℕ) : Blocks n →ₐ[ℝ] End (V n) where
  toFun b := (parity n).symm.conj (b.1.prodMap b.2)
  map_zero' := by
    ext f
    simp [LinearEquiv.conj_apply]
  map_one' := by
    apply LinearMap.ext
    intro f
    change (parity n).symm ((parity n) f) = f
    exact (parity n).symm_apply_apply _
  map_add' a b := by
    apply LinearMap.ext
    intro f
    change (parity n).symm (a.1.prodMap a.2 (parity n f) + b.1.prodMap b.2 (parity n f)) = _
    rw [map_add]
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro f
    change _ = (parity n).symm (a.1.prodMap a.2 ((parity n)
      ((parity n).symm (b.1.prodMap b.2 (parity n f)))))
    rw [LinearEquiv.apply_symm_apply]
    rfl
  commutes' a := by
    apply LinearMap.ext
    intro f
    change (parity n).symm (a • (parity n f)) = a • f
    rw [map_smul,LinearEquiv.symm_apply_apply]

def blockMap (n : ℕ) : Blocks n →ₐ[ℝ] Square n :=
  Matrix.toLinAlgEquiv'.symm.toAlgHom.comp (assemble n)

theorem block_injective (n : ℕ) : Function.Injective (blockMap n) := by
  intro u v e
  have eq : assemble n u = assemble n v := Matrix.toLinAlgEquiv'.symm.injective e
  have p := (parity n).symm.conj.injective (show
    (parity n).symm.conj (u.1.prodMap u.2) = (parity n).symm.conj (v.1.prodMap v.2) from eq)
  apply Prod.ext <;> apply LinearMap.ext
  · intro f; exact congrArg Prod.fst (LinearMap.congr_fun p (f,0))
  · intro f; exact congrArg Prod.snd (LinearMap.congr_fun p (0,f))
end Kinetic.Layer
