import LayerPair
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {A : M n → Prop} {L : List (X n)} {i j : Fin n}

theorem signed_sensor (x : X n) :
    ∑ i, spins i x = 2*(sensor x : ℝ) := by
  have equ : ∑ i, s (x (rev i)) = ∑ i, s (x i) :=
    Equiv.sum_comp mirror (fun i => s (x i))
  simp only [spins,Finset.sum_add_distrib,equ,two_mul,sensor, Int.cast_sum,spin]

theorem fixedSite (k : Fin n) (e : rev k = k) : k = 0 ∨ 2*k.val = n := by
  by_cases z : k.val = 0
  · exact Or.inl (Fin.ext z)
  right
  have d := congrArg Fin.val e
  simp only [rev,if_neg z] at d
  omega

namespace Ops
variable (h : Ops A L)
include h
theorem residual (k : Fin n) (m : A (D fun x => (sensor x : ℝ)))
    (d : ∀ i, i ≠ k → i ≠ rev k → A (D (spins i))) : A (D (spins k)) := by
  apply classFunction laws h.l h.c h.one
  intro x y g
  let f : Fin n → ℝ := fun i => spins i x - spins i y
  have q : ∑ i ∈ ({k, rev k} : Finset _), f i = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ ne => ?_)]
    · simp only [f,Finset.sum_sub_distrib,signed_sensor,g _ m,sub_self]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
    exact sub_eq_zero.mpr (g _ (d i ne.1 ne.2))
  have eq : f (rev k) = f k := by simp [f,spins,add_comm]
  change spins k x = spins k y
  apply sub_eq_zero.mp
  change f k = 0
  by_cases a : k = rev k
  · have t : ({k,rev k} : Finset _) = {k} := by rw [←a]; simp
    rw [t,Finset.sum_singleton] at q; exact q
  rw [Finset.sum_pair a,eq] at q
  linarith

theorem far (m : A (D fun x => (sensor x : ℝ))) (z : A (D fun x => s (x 0)))
    (d : ∀ i, Arm i → A (D (spins i))) (k : Fin n) (fk : rev k = k) (nk : k ≠ 0) :
    A (D fun x => s (x k)) := by
  have u : A (D (spins k)) := by
    apply h.residual k m
    intro i ne _
    rcases rev_classify i with fi|a|a
    · rcases fixedSite i fi with rfl|e
      · refine Eq.mpr (congrArg A ?_) (h.add z z)
        funext x y
        simp [spins,fi,D,diagonal,realOps]; split <;> simp
      have t := (fixedSite k fk).resolve_left nk
      exact False.elim (ne (by omega))
    · exact d i a
    · have eq : spins i = spins (rev i) := by funext x; simp [spins,add_comm]
      rw [eq]; exact d _ a
  refine Eq.mpr (congrArg A ?_) (h.scale (1/2) u)
  funext x y
  simp only [D,diagonal,realOps,spins,fk,Pi.smul_apply,smul_eq_mul]
  split <;> ring
end Ops
end Kinetic.Layer
