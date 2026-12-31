import ClockSpec
noncomputable section
namespace Kinetic
open Ising
variable {n : ℕ} [NeZero n]
omit [NeZero n] in
theorem sensor_toggle (i : Fin n) (x : X n) :
    sensor (toggle i x) = sensor x - 2*Ising.sign (x i) := by
  unfold sensor
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _
    (fun j => Ising.sign (x j)) (Finset.mem_univ i)]
  have e : (∑ j ∈ Finset.univ.erase i, Ising.sign (toggle i x j)) =
      ∑ j ∈ Finset.univ.erase i, Ising.sign (x j) := by
    apply Finset.sum_congr rfl
    intro j h
    simp [toggle, (Finset.mem_erase.mp h).1]
  rw [e,toggleAt]
  cases x i <;> simp [Ising.sign] <;> omega
omit [NeZero n] in
theorem changed_iff (i : Fin n) (x y : X n) :
    changes x y i ↔ y = toggle i x := by
  constructor
  · rintro ⟨ne,h⟩
    funext j
    by_cases e : j = i
    · subst j; rw [toggleAt]; cases hx : x i <;> cases hy : y i <;> simp_all
    · simp [toggle,e,h j e]
  · rintro rfl
    exact ⟨by rw [toggleAt]; cases x i <;> decide,fun j h => by simp [toggle,h]⟩
theorem clock_delta (r : Rates) (i : Fin n) (ε : ℝ) (x y : X n) :
    Q r (clock i ε) x y = Q r (fun _ => 1) x y + ε * Dsite r i x y := by
  classical
  have delta (f : Fin n → ℝ) : ∑ j, clock i ε j * f j = ∑ j, (1:ℝ) * f j + ε * f i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _
      (fun j => (1:ℝ)*f j) (Finset.mem_univ i)]
    have e : ∑ j ∈ Finset.univ.erase i, clock i ε j * f j = ∑ j ∈ Finset.univ.erase i, (1:ℝ)*f j := by
      exact Finset.sum_congr rfl fun j hj => by simp [clock,(Finset.mem_erase.mp hj).1]
    rw [e]; simp [clock]; ring
  unfold Q Dsite
  split
  · rw [delta]; ring
  · simpa only [changed_iff,mul_ite,mul_zero] using
      delta (fun j => if changes x y j then localRate r x j else 0)
theorem site_flip (r : Rates) (i : Fin n) (x : X n) :
    Dsite r i x (toggle i x) = localRate r x i := by
  have ne : x ≠ toggle i x := fun e => ((changed_iff i x _).mpr rfl).1 (congrFun e i)
  simp [Dsite,ne]
theorem site_support (r : Rates) (i : Fin n) (x y : X n) (h : y ≠ x) (g : y ≠ toggle i x) :
    Dsite r i x y = 0 := by simp [Dsite, Ne.symm h,g]

theorem tag_response (r : Rates) (x : X n) :
    localRate r x 0 = response r (x 0) (plus x 1) := by
  have hb (b : Bool) : (Ising.sign b : ℝ) = s b := by cases b <;> simp [Ising.sign,s]
  simp [localRate,response,plus,rev_neg,t,hb,add_comm]
theorem tag_identity (r : Rates) (x y : X n) (b : Bool)
    (h : -response r b (plus x 1) = -response r b (plus y 1))
    (h' : -response r (!b) (plus x 1) = -response r (!b) (plus y 1)) :
    plus x 1 = plus y 1 := by
  have both : r.c (plus x 1) = r.c (plus y 1) ∧ r.d (plus x 1) = r.d (plus y 1) := by
    cases b <;> simp [response] at h h' <;> exact ⟨by assumption,by assumption⟩
  have hv (z : X n) : t (z 1,z (rev 1)) = (plus z 1 : ℝ) := by
    unfold t plus
    simp only [Int.cast_add]
    cases z 1 <;> cases z (rev 1) <;> simp [s,Ising.sign]
  have db (z : X n) := r.db (z 1,z (rev 1))
  have px := r.cp (x 1,x (rev 1))
  simp only [hv] at px db
  have eq := both.2
  rw [db,db,both.1] at eq
  have hy : 0 < r.c (plus y 1) := both.1 ▸ px
  have e := Real.exp_injective (mul_left_cancel₀ hy.ne' eq)
  have he : r.k * (plus x 1 : ℝ) = r.k * (plus y 1 : ℝ) := by linarith
  exact Int.cast_injective (mul_left_cancel₀ r.nk he)
theorem clock_tag (hn : 6 ≤ n) (r : Rates) {ε τ : ℝ} (ne : ε ≠ 0) (L : List (X n))
    (base : menu L r ε τ (Q r fun _ => 1))
    (tag : menu L r ε τ (Q r (clock 0 ε))) :
    Tagged realOps (menu L r ε τ) sensor 0 1 (Dsite r 0) (fun b z => -response r b z) (response r) := by
  have hi : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by rw [rev_neg,neg_zero], by simp only [Arm,hi]; omega, sensor_toggle 0,
    fun x => ?_,fun x => ?_,fun x => ?_,site_support r 0,tag_identity r,?_,?_⟩
  · simp [Dsite,tag_response]
  · rw [site_flip,tag_response]
  · rw [site_flip]; exact (local_pos r x 0).ne'
  · exact isolateTag laws generatedClosed (a:=ε) ne base tag (clock_delta r 0 ε)
  · exact fun a _ _ _ _ _ h => h a

theorem pulse_from_sample (recov : RecoverSample) : Pulses := by
  intro n inst hn r ε τ _ ne ht L l i
  constructor
  · intro h
    by_contra nf
    refine additionalGoal n ℝ realOps laws L l sensor sensor_symm i (Ne.symm nf)
      (sensor_toggle i) (Q r (fun _ => 1)) (fun x y => ε * Dsite r i x y) _ (q_symm _ _ fun _ => rfl)
      (fun x => ?_) (fun x y a b => ?_) ?_ h
    · change ε * Dsite r i x (toggle i x) ≠ 0; rw [site_flip]; exact mul_ne_zero ne (local_pos r x i).ne'
    · change ε * Dsite r i x y = 0; rw [site_support r i x y a b,mul_zero]
    · have eq : Q r (clock i ε) = fun x y => realOps.add (Q r (fun _ => 1) x y) (ε * Dsite r i x y) :=
        funext fun x => funext (clock_delta r i ε x)
      dsimp only; rw [← eq]
      exact recov n hn r _ τ ht L l
  · exact fun f => invariantClock laws l _ (sample_symm r _ (clock_symm i f ε) τ)
theorem recovery_of_cases (recov : RecoverSample) (c : Case Constant)
    (v : Case (fun r => ¬ Constant r)) : LocalRecovery := by
  intro n inst hn r ε τ he ne ht L l
  have g : menu L r ε τ (Q r fun _ => 1) :=
    fun A a o b _ _ => recov n hn r _ τ ht L l A a o b
  have q : menu L r ε τ (Q r (clock 0 ε)) :=
    fun A a o _ u _ => recov n hn r _ τ ht L l A a o u
  have p : Propagation r L ε τ := by
    by_cases h : Constant r
    · exact c n hn r h ε τ he ne ht L l
    · exact v n hn r h ε τ he ne ht L l
  exact fromFirstAndFurther (t:=laws) l sensor_symm (sample_symm _ _ (fun _ => rfl) τ)
    (sample_symm _ _ (clock_symm 0 (by rw [rev_neg,neg_zero]) _) τ)
    (q_symm _ _ (fun _ => rfl)) (q_edges _ _ (fun _ => one_pos)) g
    (clock_tag hn r ne L g q) (p g)
end Kinetic
