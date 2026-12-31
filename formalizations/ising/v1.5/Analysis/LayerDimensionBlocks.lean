import LayerDimension
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ}

def compatible (B : End (V n)) := ∀ f : V n, B f ∘ reflect = B (f ∘ reflect)

theorem compatible_iff (M : Square n) : compatible (Matrix.toLinAlgEquiv' M) ↔ Equivariance M := by
  let R : Square n := Matrix.of (permutation realOps)
  have e (f : V n) : Matrix.toLinAlgEquiv' R f = f ∘ reflect := by
    funext x
    simp [Matrix.toLinAlgEquiv'_apply,Matrix.mulVec,dotProduct,R,permutation,ite_mul,realOps]
  rw [← commute_iff]
  change compatible _ ↔ R * M = M * R
  rw [← Matrix.toLinAlgEquiv'.injective.eq_iff,map_mul,map_mul]
  constructor
  · intro h
    apply LinearMap.ext
    intro f
    change Matrix.toLinAlgEquiv' R (Matrix.toLinAlgEquiv' M f) =
      Matrix.toLinAlgEquiv' M (Matrix.toLinAlgEquiv' R f)
    rw [e,e,h f]
  intro h f
  rw [← e,← e]
  exact LinearMap.congr_fun h f

theorem compatible_assemble (b : Blocks n) : compatible (assemble n b) := by
  intro f
  have pm : parity n (f ∘ reflect) = ((parity n f).1,-(parity n f).2) := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x <;>
      simp only [parity,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,
        refl_refl,Submodule.coe_neg,Pi.neg_apply] <;> ring
  change ((parity n).symm (b.1.prodMap b.2 (parity n f))) ∘ reflect =
    (parity n).symm (b.1.prodMap b.2 (parity n (f ∘ reflect)))
  rw [pm,LinearMap.prodMap_apply,LinearMap.prodMap_apply,map_neg]
  funext x
  exact congrArg₂ (· + ·) ((b.1 (parity n f).1).property x) ((b.2 (parity n f).2).property x)

theorem exists_assemble (B : End (V n)) (h : compatible B) : ∃ b, assemble n b = B := by
  have pos : ∀ f ∈ evenSpace n, B f ∈ evenSpace n := by
    intro f hf x
    have e : f ∘ reflect = f := funext hf
    exact congrFun ((h f).trans (congrArg B e)) x
  have neg : ∀ f ∈ oddSpace n, B f ∈ oddSpace n := by
    intro f hf x
    have e : f ∘ reflect = -f := funext hf
    exact congrFun (((h f).trans (congrArg B e)).trans (map_neg B f)) x
  refine ⟨(B.restrict pos,B.restrict neg),?_⟩
  apply LinearMap.ext
  intro f
  change B (parity n f).1.val + B (parity n f).2.val = B f
  rw [← map_add]
  exact congrArg B ((parity n).symm_apply_apply f)

theorem block_iff (M : Square n) :
    M ∈ (blockMap n).range ↔ Equivariance M := by
  rw [← compatible_iff]
  constructor
  · rintro ⟨b,rfl⟩
    change compatible (Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm (assemble n b)))
    rw [AlgEquiv.apply_symm_apply]
    exact compatible_assemble b
  intro h
  obtain ⟨b,r⟩ := exists_assemble _ h
  exact ⟨b,Matrix.toLinAlgEquiv'.symm_apply_eq.mpr r⟩

theorem actual_blocks (h : MainEquality) [NeZero n] (hn : 6 ≤ n)
    (r : Rates) (ε τ : ℝ) (he : -1 < ε) (ne : ε ≠ 0) (ht : 0 < τ)
    (L : List (X n)) (l : StateList L) (M : Square n) :
    MagnetizationAlgebra realOps laws.toCoordinates L sensor (sample r (fun _ => 1) τ)
      (sample r (clock 0 ε) τ) M ↔ M ∈ (blockMap n).range := by
  rw [sensorGoal n ℝ realOps laws L l sensor, h n hn r ε τ he ne ht L l,block_iff]

theorem commutant_dimension (hn : 6 ≤ n) :
    Module.finrank ℝ (blockMap n).range = dplus n ^ 2 + (2^n-dplus n)^2 := by
  have inj : Function.Injective (blockMap n).toLinearMap := block_injective n
  have dim := LinearMap.finrank_range_of_inj inj
  change Module.finrank ℝ (LinearMap.range (blockMap n).toLinearMap) = _
  rw [dim,Module.finrank_prod,Module.finrank_linearMap,Module.finrank_linearMap,
    odd_dimension hn,even_dimension hn]
  simp only [dplus,pow_two]
end Kinetic.Layer
