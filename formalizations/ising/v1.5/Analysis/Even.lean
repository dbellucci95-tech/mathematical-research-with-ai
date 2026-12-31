import LayerPair
import Clock
import SpectralAlgebra
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} {A : M n → Prop} {L : List (X n)}
def rawAll (n : ℕ) : M n := ∑ i : Fin n, tf i (fun _ => 1)
def negX (x : X n) : X n := fun i => !(x i)
def diffSet (x y : X n) := Finset.univ.filter (fun i => x i ≠ y i)
def shell (k : ℕ) : M n := fun x y => if (diffSet x y).card = k then 1 else 0
theorem difToggle (x y : X n) (i : Fin n) :
    diffSet (toggle i x) y = if i ∈ diffSet x y then (diffSet x y).erase i else insert i (diffSet x y) := by
  ext j
  by_cases e : j = i
  · subst j; cases h : x i <;> cases g : y i <;> simp [diffSet,h,g]
  · split <;> simp [e,diffSet,toggle]
namespace Ops
variable (h : Ops A L)
include h
theorem raw_apply (B : M n) (x y : X n) :
    product realOps L (rawAll n) B x y = ∑ i, B (toggle i x) y := by
  unfold product
  rw [sum_eq_Finset L h.l]; simp only [rawAll, Finset.sum_apply,realOps, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [tf,shift,ite_mul]
theorem shells (raw : A (rawAll n)) (k : ℕ) : A (shell k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      have e (x y : X n) : (diffSet x y).card = 0 ↔ x=y := by
        simp [diffSet,Finset.card_eq_zero,Finset.filter_eq_empty_iff,funext_iff]
      refine Eq.mpr (congrArg A ?_) h.one
      funext x y
      simp [shell,e,D,diagonal,realOps]
    | succ k =>
      have prev : A ((if k=0 then (0 : ℝ) else (n:ℝ)-(k-1:ℕ)) • shell (k-1)) := by
        by_cases z : k = 0
        · rw [if_pos z, zero_smul]; exact h.c.1
        exact h.scale _ (ih _ (by omega))
      refine Eq.mpr (congrArg A ?_) (h.scale ((↑k+1:ℝ)⁻¹) (h.sub (h.mul raw (ih k (by omega))) prev))
      funext x y
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,h.raw_apply]
      let d := diffSet x y
      have pt (i : Fin n) : shell k (toggle i x) y =
          (if i ∈ d then (if d.card = k+1 then (1:ℝ) else 0) else 0) +
          (if i ∉ d then (if d.card+1 = k then (1:ℝ) else 0) else 0) := by
        unfold shell
        rw [difToggle]
        by_cases p : i ∈ d
        · have hh := Finset.card_pos.mpr (show d.Nonempty from ⟨i,p⟩)
          simp [show diffSet x y = d from rfl, p,Finset.card_erase_of_mem p,
            show d.card-1=k ↔ d.card=k+1 by omega]
        · simp [show diffSet x y = d from rfl,p,Finset.card_insert_of_not_mem p]
      simp only [pt, Finset.sum_add_distrib]
      rw [← Finset.sum_filter,← Finset.sum_filter (p:=fun i => i ∉ d)]
      simp only [Finset.sum_const,
        Finset.filter_mem_eq_inter, Finset.univ_inter,nsmul_eq_mul]
      have cm : (Finset.univ.filter fun i => i ∉ d).card = n-d.card := by
        rw [show (Finset.univ.filter fun i => i ∉ d) = dᶜ by ext; simp,Finset.card_compl,Fintype.card_fin]
      rw [cm, Nat.cast_sub (by simpa using d.card_le_univ)]
      simp only [shell,show diffSet x y = d from rfl]
      by_cases a : d.card = k + 1
      · simp [a,show k+1+1 ≠ k by omega, show k+1 ≠ k-1 by omega]
        field_simp
      by_cases b : d.card+1 = k
      · simp [a,b,show k ≠ 0 by omega, show k-1=d.card by omega]
      by_cases z : k = 0
      · simp [a,b,if_pos z]
      · simp [a,b,z,show d.card ≠ k-1 by omega]

theorem complement (raw : A (rawAll n)) : A (shift negX (fun _ => 1)) := by
  refine Eq.mpr (congrArg A ?_) (h.shells raw n)
  funext x y
  have e : (diffSet x y).card = n ↔ y = negX x := by
    rw [show (diffSet x y).card = n ↔ diffSet x y = Finset.univ by simpa using (Finset.card_eq_iff_eq_univ (s:=diffSet x y))]
    simp only [Finset.ext_iff,diffSet,Finset.mem_filter,Finset.mem_univ,true_and,iff_true,funext_iff]
    exact forall_congr' (fun i => by unfold negX; cases x i <;> cases y i <;> decide)
  simp [shift,shell,e]
theorem twist {f : F n} {g : X n → X n} (p : A (shift g fun _ => 1))
    (iv : ∀ x, g (g x) = x) (q : A (D f)) : A (D (fun x => f (g x))) := by
  have e : D f = shift id f := by funext x y; simp [D,diagonal,realOps,shift,eq_comm]
  rw [e] at q
  refine Eq.mpr (congrArg A ?_) (h.mul (h.mul p q) p)
  rw [h.twoProd,h.twoProd]
  funext x y
  simp [D,diagonal,realOps,shift,iv,eq_comm]
end Ops
end Kinetic.Layer
