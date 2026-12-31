import Model
noncomputable section
namespace Kinetic
theorem ratio (r : Rates) (x : Pair) :
    (sig r x).2.1 / (sig r x).2.2.1 = Real.exp (4*r.k*s x.1) := by
  apply (div_eq_iff (mul_pos (r.cp x) (r.dp (flip x))).ne').mpr
  simp only [sig, r.db]
  have h : 4*r.k*s x.1 + 2*(r.b+r.k*t (flip x)) = 2*(r.b+r.k*t x) := by
    rcases x with ⟨i,j⟩
    cases i <;> simp [flip,t,s] <;> ring
  rw [← h, Real.exp_add]
  ring

theorem signature : Signature := by
  intro r hn x y e
  have he := (ratio r x).symm.trans (by rw [e, ratio])
  have hs := mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) r.nk) (Real.exp_injective he)
  have f : x.1 = y.1 := by
    revert hs
    cases x.1 <;> cases y.1 <;> norm_num [s]
  have p := congrArg Prod.fst e
  have q := congrArg (fun z => z.2.2.2) e
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  change i = k at f
  subst k
  by_contra h
  apply hn
  cases i <;> cases j <;> cases l <;> norm_num [sig,t,s,flip] at p q h <;> constructor <;> first | assumption | symm; assumption

theorem weight_pos : Positivity := by
  intro r x
  have hn : r.c (t x) ≠ r.c (t (flip x)) ∨ r.d (t x) ≠ r.d (t (flip x)) := by
    by_contra! h
    have e := ratio r x
    simp only [sig,h.1,h.2,div_self (mul_pos (r.cp (flip x)) (r.dp (flip x))).ne'] at e
    have hz := Real.exp_injective (e.symm.trans Real.exp_zero.symm)
    exact mul_ne_zero (mul_ne_zero (by norm_num) r.nk) (by cases x.1 <;> norm_num [s]) hz
  unfold weight
  rcases hn with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))

theorem constant_law : ConstantLaw := by
  intro r h
  let a := fun x => r.c (t x) * Real.exp (r.b+r.k*t x)
  have hp (x) : 0 < a x := mul_pos (r.cp x) (Real.exp_pos _)
  have hs (x) : a x ^ 2 = prod r (t x) := by
    unfold prod a
    rw [r.db, two_mul, Real.exp_add (r.b+r.k*t x) (r.b+r.k*t x)]
    ring
  refine ⟨a (false,true), hp _, ?_⟩
  intro x
  have he : a x ^ 2 = a (false,true) ^ 2 := by
    rw [hs,hs]
    rcases x with ⟨i,j⟩
    cases i <;> cases j <;> norm_num [t,s] <;> first | exact h.1 | exact h.2.symm
  have hf : a x = a (false,true) := by nlinarith [hp x,hp (false,true)]
  rw [← hf]
  unfold a
  rw [r.db, two_mul, Real.exp_add (r.b+r.k*t x) (r.b+r.k*t x), Real.exp_neg, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne']
  simp [mul_assoc]

theorem coefficients : Coefficients := by
  intro a b k ha hk C S A
  have hc : 0 < C := half_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have hs : S ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    exact sub_ne_zero.mpr (fun e => hk (by linarith [Real.exp_injective e]))
  have hA : 0 < A := mul_pos ha (half_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)))
  have ht : 0 < 2*C+S := by unfold C S; linarith [Real.exp_pos k,Real.exp_pos (-k)]
  refine ⟨mul_pos hA (sq_pos_of_ne_zero hs), mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) hA.ne') hc.ne') hs, ?_⟩
  rw [show -2*A*C*S - A*S^2 = (-A)*S*(2*C+S) by ring]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hA.ne') hs) ht.ne'

theorem interpolation : Interpolation := by
  classical
  intro I J _ v hv U h a ha hn g
  have single (x : I) (S : Finset I) : ∃ f ∈ U, f x = a x ∧ ∀ y ∈ S, y ≠ x → f y = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨a,ha,rfl,by simp⟩
    | @insert y T _ ih =>
      obtain ⟨f,hf,fx,ft⟩ := ih
      by_cases ey : y = x
      · exact ⟨f,hf,fx,by intro z hz ne; exact ft z ((Finset.mem_insert.mp hz).resolve_left (by rw [ey]; exact ne)) ne⟩
      have hh : ∃ j, v x j ≠ v y j := by
        by_contra! hne
        exact ey (hv (funext hne)).symm
      obtain ⟨j,hj⟩ := hh
      refine ⟨_, U.smul_mem (v x j - v y j)⁻¹ (U.sub_mem (h f hf j) (U.smul_mem (v y j) hf)), ?_, ?_⟩
      · simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← sub_mul,inv_mul_cancel_left₀ (sub_ne_zero.mpr hj),fx]
      · intro z hz hzx
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp
        · simp [ft z hz hzx]
  choose f hf fx fs using fun x => single x Finset.univ
  have eq : g = ∑ x, (g x / a x) • f x := by
    funext y
    rw [Finset.sum_apply,Finset.sum_eq_single y]
    · simp [fx, hn]
    · intro z _ hzy
      simp [fs z y (Finset.mem_univ _) (Ne.symm hzy)]
    · simp
  rw [eq]
  exact U.sum_mem fun i _ => U.smul_mem _ (hf i)
end Kinetic
