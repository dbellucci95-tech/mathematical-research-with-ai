import Spectral
import LayerOps
noncomputable section
namespace Kinetic
open Ising Layer
open scoped Classical
variable {n : ℕ} [NeZero n]

theorem constant_transition (hn : 6 ≤ n) (r : Rates) {a : ℝ} (ha : 0 < a)
    (law : ∀ x, r.c (t x) = a * Real.exp (-(r.b+r.k*t x)) ∧ r.d (t x) = a * Real.exp (r.b+r.k*t x))
    (i : Fin n) (x y : X n) (ch : changes x y i) :
    Real.sqrt (gibbs r x) * localRate r x i / Real.sqrt (gibbs r y) = a := by
  have one : (1 : Fin n) ≠ 0 := by
    have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
    exact Fin.ne_of_val_ne (by rw [h1]; symm; exact Nat.zero_ne_one)
  have he : localRate r x i * localRate r y i = a^2 := by
    simp only [localRate, ← ch.2 (i+1) (by simpa using one), ← ch.2 (i-1) (by simpa using one)]
    have q := ch.1
    have lw := law (x (i-1),x (i+1))
    cases ex : x i <;> cases ey : y i <;> simp [ex,ey,lw] at q ⊢
    all_goals
      rw [mul_mul_mul_comm,←Real.exp_add]
      conv_lhs => arg 2; arg 1; ring_nf
      simp [sq]
  have hs : (Real.sqrt (gibbs r x) * localRate r x i)^2 = (a * Real.sqrt (gibbs r y))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (gibbs_pos r x).le,Real.sq_sqrt (gibbs_pos r y).le,
      ←he,sq,←mul_assoc,edge_balance hn r x y i ch]
    ring
  rw [div_eq_iff (Real.sqrt_pos.mpr (gibbs_pos r y)).ne']
  have hx := mul_pos (Real.sqrt_pos.mpr (gibbs_pos r x)) (local_pos r x i)
  have hy := mul_pos ha (Real.sqrt_pos.mpr (gibbs_pos r y))
  nlinarith

theorem rotate_constant (hn : 6 ≤ n) (r : Rates) {a : ℝ} (ha : 0 < a)
    (law : ∀ x, r.c (t x) = a * Real.exp (-(r.b+r.k*t x)) ∧ r.d (t x) = a * Real.exp (r.b+r.k*t x)) :
    (rotate (W r) (Matrix.of (Q r (fun _ : Fin n => 1))) : M n) =
    a • (∑ i,tf i (fun _ => 1)) - D (fun x => ∑ i, localRate r x i) := by
  funext x y
  rw [rotate_apply]
  change _ = a * (∑ i,tf i (fun _ => 1)) x y - D (fun x => ∑ i, localRate r x i) x y
  simp only [Finset.sum_apply]
  by_cases e : x = y
  · subst y
    have z : (∑ i, tf i (fun _ => 1) x x) = 0 := by
      exact Finset.sum_eq_zero fun i _ => by simp [tf,shift,(togSelfNe i x).symm]
    rw [Q,if_pos rfl,z,mul_comm (Real.sqrt _),mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (gibbs_pos r x)).ne']
    simp [D,diagonal]
  · have z : D (fun x => ∑ i, localRate r x i) x y = 0 := by simp [D,diagonal,e,realOps]
    rw [Q,if_neg e,z,sub_zero,Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases c : changes x y i
    · rw [if_pos c,one_mul,constant_transition hn r ha law i x y c]
      simp [tf,shift,(changes_iff i x y).mp c]
    · simp [c,tf,shift,mt (changes_iff i x y).mpr c]

theorem rotate_diag (r : Rates) (f : F n) :
    rotate (W r) (Matrix.of (D f)) = Matrix.of (D f) := by
  apply Matrix.ext
  intro i j
  rw [rotate_apply]
  by_cases e : i = j
  · subst j
    rw [mul_comm,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (gibbs_pos r i)).ne']
    rfl
  · simp [D,diagonal,realOps,e]

theorem conjugation (hn : 6 ≤ n) {r : Rates} (hc : Constant r) {A : M n → Prop}
    {L : List (X n)} (h : Ops A L) (q : A (Q r (fun _ => 1))) (m : A (D fun x => (sensor x : ℝ))) :
    ∃ A' : M n → Prop, Ops A' L ∧ A' (∑ i,tf i (fun _ => 1)) ∧
        A' (D (fun x => ∑ i, localRate r x i)) ∧ (∀ f, A (D f) ↔ A' (D f)) := by
  let R := rotate (W (n:=n) r)⁻¹
  let A' : M n → Prop := fun B => A (R (Matrix.of B))
  have di (f : F n) : A (D f) ↔ A' (D f) := by
    change A (D f) ↔ A (rotate (W r)⁻¹ (Matrix.of (D f)))
    have eq := unrotate (W r) (Matrix.of (D f))
    rw [rotate_diag] at eq
    rw [eq]
    rfl
  have ops : Ops A' L := by
    refine ⟨h.l,?_,(di _).mp h.one⟩
    refine ⟨?_,?_,?_,?_⟩
    · change A (R 0)
      rw [map_zero]
      exact h.c.1
    · intro B C b c
      change A (R (Matrix.of B + Matrix.of C))
      rw [map_add]
      exact h.c.2.1 _ _ b c
    · intro a B b
      change A (R (a • Matrix.of B))
      rw [map_smul]
      exact h.c.2.2.1 a _ b
    · intro B C b c
      rw [product_eq_matrix L h.l]
      change A (R (Matrix.of B * Matrix.of C))
      rw [map_mul]
      have h' := h.mul (B := R (Matrix.of B)) (C := R (Matrix.of C)) b c
      rw [product_eq_matrix L h.l] at h'
      exact h'
  obtain ⟨a,ha,law⟩ := constant_law r hc
  have qr : A' (rotate (W r) (Matrix.of (Q r (fun _ => 1)))) := by
    change A (rotate (W r)⁻¹ (rotate (W r) (Matrix.of (Q r (fun _ => 1)))))
    rw [unrotate]
    exact q
  rw [rotate_constant hn r ha law] at qr
  let F₀ := ∑ i : Fin n, tf i (fun _ => 1)
  have raw : A' (a • F₀) := by
    refine Eq.mpr (congrArg A' ?_) (ops.twice ((di _).mp m) qr)
    funext x y
    change a * F₀ x y = ((sensor x : ℝ) - ↑(sensor y)) ^ 2 / 4 * (a * F₀ x y - D (fun x => ∑ i,localRate r x i) x y)
    simp only [F₀,Finset.sum_apply]
    by_cases xy : x = y
    · subst y
      simp [tf,shift,fun i => (togSelfNe i x).symm]
    · have z : D (fun x => ∑ i, localRate r x i) x y = 0 := by simp [D,diagonal,realOps,xy]
      rw [z,sub_zero,mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases ey : y = toggle i x
      · rw [ey, changeSum]
        cases hx : x i <;> norm_num [Ising.sign]
      · simp [tf,shift,ey]
  have flips := ops.scale a⁻¹ raw
  rw [inv_smul_smul₀ ha.ne'] at flips
  have esc := ops.sub raw qr
  unfold F₀ at esc
  rw [sub_sub_cancel] at esc
  exact ⟨A',ops,flips,esc,di⟩
end Kinetic
