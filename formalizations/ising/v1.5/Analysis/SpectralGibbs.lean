import SpectralSpec
noncomputable section
namespace Kinetic
open Ising
variable {n : Nat} [NeZero n]
theorem gibbs_pos (r : Rates) (x : X n) : 0 < gibbs r x := Real.exp_pos _
theorem energy_flip (hn : 6 ≤ n) (r : Rates) (x y : X n) (i : Fin n) (h : changes x y i) :
    energyLog r x - energyLog r y =
      (s (x i)-s (y i)) * (r.b+r.k*t (x (i-1),x (i+1))) := by
  have one : (1 : Fin n) ≠ 0 := by
    have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    exact Fin.ne_of_val_ne (by rw [h1]; symm; exact Nat.zero_ne_one)
  have f : i + 1 ≠ i := by simpa using one
  have b : i - 1 ≠ i := by simpa using one
  let d := s (x i) - s (y i)
  have delta (j : Fin n) :
      r.b * s (x j) + r.k * s (x j) * s (x (j+1)) -
        (r.b * s (y j) + r.k * s (y j) * s (y (j+1))) =
      (if j = i then d * (r.b + r.k * s (x (i+1))) else 0) +
      (if j = i-1 then d * r.k * s (x (i-1)) else 0) := by
    by_cases ji : j = i
    · subst j
      rw [if_pos rfl, if_neg b.symm, ← h.2 _ f]
      unfold d
      ring
    rw [if_neg ji, ← h.2 _ ji]
    by_cases je : j = i-1
    · subst j
      rw [if_pos rfl,sub_add_cancel]
      unfold d
      ring
    have jn : j+1 ≠ i := fun e => je (eq_sub_iff_add_eq.mpr e)
    rw [if_neg je,← h.2 _ jn]
    ring
  unfold energyLog
  rw [← Finset.sum_sub_distrib]
  simp_rw [delta]
  rw [Finset.sum_add_distrib]
  simp [d,t]
  ring

theorem edge_balance (hn : 6 ≤ n) (r : Rates) (x y : X n) (i : Fin n) (h : changes x y i) :
    gibbs r x * localRate r x i = gibbs r y * localRate r y i := by
  have one : (1 : Fin n) ≠ 0 := by
    have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    exact Fin.ne_of_val_ne (by rw [h1]; symm; exact Nat.zero_ne_one)
  have hi := energy_flip hn r x y i h
  have hn' := h.1
  simp only [localRate, gibbs, ← h.2 (i+1) (by simpa using one), ← h.2 (i-1) (by simpa using one)]
  cases ex : x i <;> cases ey : y i <;> simp [ex,ey,s] at hn' hi ⊢
  · rw [r.db, ← mul_assoc, mul_right_comm, ← Real.exp_add, show energyLog r x +
       2 * (r.b + r.k * t (x (i-1), x (i+1))) = energyLog r y by linarith]
  · rw [r.db, ← mul_assoc, mul_right_comm (Real.exp (energyLog r y)), ← Real.exp_add,
      show energyLog r y + 2 * (r.b + r.k * t (x (i-1), x (i+1))) = energyLog r x by linarith]

theorem detailed_balance (hn : 6 ≤ n) (r : Rates) (w : Fin n → ℝ) (x y : X n) :
    gibbs r x * Q r w x y = gibbs r y * Q r w y x := by
  classical
  by_cases e : x = y
  · rw [e]
  rw [Q,Q,if_neg e, if_neg (Ne.symm e),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have re : changes y x i ↔ changes x y i :=
    ⟨fun h => ⟨h.1.symm,fun j hj => (h.2 j hj).symm⟩,
     fun h => ⟨h.1.symm,fun j hj => (h.2 j hj).symm⟩⟩
  rw [if_congr re rfl rfl]
  split
  · rename_i h
    rw [mul_left_comm,mul_left_comm (gibbs r y),edge_balance hn r x y i h]
  · simp

theorem balance_target : BalanceTarget := by
  intro n inst hn
  exact detailed_balance hn

theorem gibbs_reflect (r : Rates) (x : X n) : gibbs r (reflect x) = gibbs r x := by
  unfold gibbs energyLog
  apply congrArg Real.exp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · exact Equiv.sum_comp mirror (fun i => r.b * s (x i))
  · let mirrorStep : Equiv.Perm (Fin n) := (Equiv.addRight (1 : Fin n)).trans mirror
    rw [← Equiv.sum_comp mirrorStep (fun i => r.k * s (x i) * s (x (i+1)))]
    apply Finset.sum_congr rfl
    intro i _
    change r.k * s (x (rev i)) * s (x (rev (i + 1))) =
      r.k * s (x (rev (i + 1))) * s (x (rev (i + 1) + 1))
    have eq : rev (i+1) + 1 = rev i := by rw [rev_neg,rev_neg,neg_add]; abel
    rw [eq]
    ring

theorem q_selfadjoint (hn : 6 ≤ n) (r : Rates) (w : Fin n → ℝ) :
    adjoint r (Q r w) = Q r w := by
  funext i j
  unfold adjoint
  rw [detailed_balance hn r w j i,mul_comm, mul_div_cancel_right₀ _ (gibbs_pos r i).ne']
end Kinetic
