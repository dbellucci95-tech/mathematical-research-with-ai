import RealSpec
noncomputable section
namespace Kinetic
open Ising
variable {n : Nat} [NeZero n]
omit [NeZero n] in
theorem rev_neg (i : Fin n) : rev i = -i := by
  ext
  simp only [rev, Fin.coe_neg]
  split
  · rename_i h; simp [h]
  · rw [Nat.mod_eq_of_lt (by omega)]
def mirror : Equiv.Perm (Fin n) := ⟨rev,rev,rev_rev,rev_rev⟩
omit [NeZero n] in
theorem sensor_symm : Symmetric (@sensor n) := by
  intro x
  exact Equiv.sum_comp mirror (fun i => Ising.sign (x i))
theorem local_pos (r : Rates) (x : X n) (i : Fin n) : 0 < localRate r x i := by
  simp only [localRate]
  split
  · exact r.cp _
  · exact r.dp _
theorem local_symm (r : Rates) (x : X n) (i : Fin n) :
    localRate r (reflect x) (rev i) = localRate r x i := by
  have a : rev (rev i-1) = i+1 := by simp [rev_neg,sub_eq_add_neg,add_comm]
  have b : rev (rev i+1) = i-1 := by simp [rev_neg,sub_eq_add_neg,add_comm]
  simp only [localRate,reflect,a,b,rev_rev,t,add_comm]
omit [NeZero n] in
theorem changes_symm (x y : X n) (i : Fin n) :
    changes (reflect x) (reflect y) (rev i) ↔ changes x y i := by
  simp only [changes,reflect,rev_rev]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h,fun j hj => by simpa using h' (rev j) (fun e => hj (rev_inj e))⟩
  · rintro ⟨h,h'⟩
    exact ⟨h,fun j hj => h' _ (fun e => hj (by rw [← e,rev_rev]))⟩
theorem q_symm (r : Rates) (w : Fin n → ℝ) (hw : ∀ i, w (rev i) = w i) :
    Equivariance (Q r w) := by
  classical
  intro x y
  have re : reflect x = reflect y ↔ x = y := ⟨reflectInj,congrArg _⟩
  simp only [Q,re]
  split
  · congr 1
    rw [← Equiv.sum_comp mirror (fun i => w i * localRate r (reflect x) i)]
    simp only [mirror,Equiv.coe_fn_mk,hw,local_symm]
  · rw [← Equiv.sum_comp mirror (fun i => if changes (reflect x) (reflect y) i then w i * localRate r (reflect x) i else 0)]
    simp only [mirror,Equiv.coe_fn_mk,hw,local_symm,changes_symm]

theorem q_edges (r : Rates) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (x y : X n) (hne : x ≠ y) :
    Q r w x y ≠ 0 ↔ Adj x y := by
  classical
  rw [Q,if_neg hne]
  constructor
  · intro hn
    by_contra h
    apply hn
    exact Finset.sum_eq_zero fun i _ => if_neg (fun hi => h ⟨i,hi⟩)
  · rintro ⟨i,hi⟩
    have h : changes x y i := hi
    apply ne_of_gt
    apply Finset.sum_pos'
    · intro j _
      split
      · exact (mul_pos (hw _) (local_pos r x _)).le
      · exact le_rfl
    · exact ⟨i,Finset.mem_univ _,by rw [if_pos h]; exact mul_pos (hw _) (local_pos r x _)⟩

omit [NeZero n] in
theorem commute_iff (M : Matrix (X n) (X n) ℝ) :
    Commute (Matrix.of (permutation realOps)) M ↔ Equivariance M := by
  classical
  let R : Matrix (X n) (X n) ℝ := Matrix.of (permutation realOps)
  have left (i j) : (R*M) i j = M (reflect i) j := by
    simp [Matrix.mul_apply,R,permutation,realOps,ite_mul]
  have right (i j) : (M*R) i j = M i (reflect j) := by
    have hv (k : X n) : reflect k = j ↔ k = reflect j :=
      ⟨fun h => by rw [← h,refl_refl],fun h => by rw [h,refl_refl]⟩
    simp [Matrix.mul_apply,R,permutation,realOps,mul_ite,hv]
  change R*M = M*R ↔ _
  constructor
  · intro h i j
    rw [← left,h,right,refl_refl]
  · intro h
    ext i j
    rw [left,right]
    simpa using h i (reflect j)

theorem sample_symm (r : Rates) (w : Fin n → ℝ) (hw : ∀ i, w (rev i) = w i) (τ : ℝ) :
    Equivariance (sample r w τ) := by
  have h := (commute_iff (Matrix.of (Q r w))).mpr (q_symm r w hw)
  exact (commute_iff _).mp ((h.smul_right τ).exp_right ℝ)
theorem clock_symm (k : Fin n) (hk : rev k = k) (ε : ℝ) :
    ∀ i, clock k ε (rev i) = clock k ε i := by
  intro i
  have h : rev i = k ↔ i = k :=
    ⟨fun h => rev_inj (h.trans hk.symm),by rintro rfl; exact hk⟩
  simp [clock,h]
theorem reverse_inclusion (r : Rates) (ε τ : ℝ) (L : List (X n)) (hl : StateList L)
    (M : Mat n ℝ) (h : Generated realOps L sensor (sample r (fun _ => 1) τ)
      (sample r (clock 0 ε) τ) M) : Equivariance M := by
  apply h _ (equivariantClosed laws.toCoordinates hl)
  · exact diagEquivariant _ _ fun _ => rfl
  · exact sample_symm r _ (fun _ => rfl) τ
  · exact sample_symm r _ (clock_symm 0 (by rw [rev_neg,neg_zero]) _) τ
  · intro a
    apply diagEquivariant
    intro x
    rw [sensor_symm x]
theorem from_local (h : LocalRecovery) : MainEquality := by
  intro n inst hn r ε τ he hne ht L hl
  exact (localLikelihood (t:=laws) hn hl (h n hn r ε τ he hne ht L hl) (Q r (fun _ => 1))).1
end Kinetic
