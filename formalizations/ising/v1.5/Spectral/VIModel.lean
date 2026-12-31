import SampleFast
noncomputable section
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample Ising
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem terminal_in_box (t : Fin 7) : Box (terminal t) := by
  intro x
  simp only [terminal]
  split <;> norm_num

theorem exact_vector (b k : ℝ) (nk : k ≠ 0) (p : params true b k)
    (w : List Letter) (hw : w ∈ menu true) (t : Fin 7) (i : Idx) :
    let a := (transfer b k nk w).mulVec (terminal t) (decode i)
    let c := realN (vectorT (get true) t w i)
    |a - c| ≤ 1 / 10^21 ∧ |a| ≤ 2 ∧ |c| ≤ 1 := by
  have bu := terminal_in_box t
  have h := scaled_error b k nk bu (steps w)
    (by simpa only [steps,List.length_map] using ((menu_iff _ _).mp hw).2.1) (decode i)
  rw [←transfer_history, ←cast_vector true b k nk p, ←vector_eq, ←mul_sub, abs_mul,
    abs_of_pos D_pos] at h
  have he := (lt_div_iff₀' D_pos).mpr h
  have hc := (history_error D_pos b k nk bu (steps w)).1 (decode i)
  rw [←cast_vector true b k nk p,←vector_eq] at hc
  have hb := (abs_of_nonneg hc.1).trans_le hc.2
  have ha := abs_sub_le_iff.mp he.le
  dsimp only
  constructor
  · exact he.le.trans (by norm_num [D,Sample.D])
  refine ⟨?_,hb⟩
  apply (abs_le.mpr _)
  have he' : (19372:ℝ) / D ≤ 1 := by norm_num [D, Sample.D]
  constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2,he']

theorem exact_vector_product (b k : ℝ) (nk : k ≠ 0) (p : params true b k)
    (w : List Letter) (hw : w ∈ menu true) (t : Fin 7) (i j : Idx) :
    let a := (transfer b k nk w).mulVec (terminal t)
    let q := vectorT (get true) t w
    |a (decode i) * a (decode j) - ((q i * q j : ℕ) : ℝ) / (D : ℝ)^2| ≤ 3 / 10^21 := by
  let a := (transfer b k nk w).mulVec (terminal t)
  let c := fun x => realN (vectorT (get true) t w x)
  let q := vectorT (get true) t w
  have hi := exact_vector b k nk p w hw t i
  have hj := exact_vector b k nk p w hw t j
  have eq : ((q i * q j : ℕ) : ℝ) / (D : ℝ)^2 = c i * c j := by
    simp only [c,realN,q,sq,Nat.cast_mul,div_mul_div_comm]
  dsimp only
  rw [eq]
  rw [show (a (decode i) * a (decode j) - c i * c j) =
    a (decode i) * (a (decode j) - c j) + (a (decode i) - c i) * c j by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hi.2.1 hj.1 (abs_nonneg _) (by norm_num))
    (mul_le_mul hi.1 hj.2.2 (abs_nonneg _) (by norm_num))).trans (by norm_num)

def fullWord (w : Fin 79) : List Letter :=
  (menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩

theorem fullWord_mem (w : Fin 79) : fullWord w ∈ menu true := List.get_mem _ _

def fullA (b k : ℝ) (nk : k ≠ 0) : Fin 79 → Fin 64 → (Fin 7 × Fin 7) → ℝ :=
  fun w i y => likelihood b k nk y.1 (fullWord w) y.2 (decode i)

theorem initial_sum (b k : ℝ) (nk : k ≠ 0) (w : Fin 79) (i j : Fin 64) :
    (∑ y, fullA b k nk w i y * fullA b k nk w j y) =
      if tally (decode i) = tally (decode j)
      then ∑ t : Fin 7, (transfer b k nk (fullWord w)).mulVec (terminal t) (decode i) *
        (transfer b k nk (fullWord w)).mulVec (terminal t) (decode j)
      else 0 := by
  have t : ∀ a : Fin 64, tally (decode a) < 7 := by decide +kernel
  let s : Fin 7 := ⟨tally (decode i),t i⟩
  rw [Fintype.sum_prod_type,Finset.sum_eq_single s]
  · have hs : tally (decode i) = s.val := rfl
    by_cases h : tally (decode i) = tally (decode j)
    · have h' := h.symm.trans hs
      simp only [fullA,likelihood,if_pos hs,if_pos h',if_pos h]
    · have h' : tally (decode j) ≠ s.val := fun e => h (hs.trans e.symm)
      simp only [fullA,likelihood,if_neg h',if_neg h,mul_zero,Finset.sum_const_zero]
  · intro l _ ne
    have e : tally (decode i) ≠ l.val := fun eq => ne (Fin.ext eq.symm)
    simp only [fullA,likelihood,if_neg e,zero_mul,Finset.sum_const_zero]
  · simp

theorem fullA_close (b k : ℝ) (nk : k ≠ 0) (p : params true b k) (i j : Fin 64) :
    |(∑ w, ∑ y, fullA b k nk w i y * fullA b k nk w j y) -
     (if tally (decode i) = tally (decode j)
      then (((∑ w : Fin 79, ∑ t : Fin 7,
        vectorT (get true) t ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) i *
        vectorT (get true) t ((menu true).get ⟨w.val, by rw [menu_lengths.2]; exact w.isLt⟩) j : ℕ) : ℝ) / 10^52)
      else 0)| ≤ 1/10^14 := by
  by_cases h : tally (decode i) = tally (decode j)
  · have eqD : (D : ℝ)^2 = 10^52 := by norm_num [D,Sample.D]
    simp only [initial_sum,if_pos h,Nat.cast_sum,Finset.sum_div,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine le_trans (b := ∑ _w : Fin 79, ∑ _t : Fin 7, (3:ℝ)/10^21) ?_ ?_
    · apply Finset.sum_le_sum
      intro w _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro t _
      rw [←eqD]
      exact exact_vector_product b k nk p (fullWord w) (fullWord_mem w) t i j
    · norm_num
  · simp only [initial_sum,if_neg h,Finset.sum_const_zero,sub_zero,abs_zero]
    norm_num

def fullWordEquiv : Fin 79 ≃ Word true :=
  Equiv.ofBijective (fun w => ⟨fullWord w,fullWord_mem w⟩) (by
    constructor
    · intro a b h
      have g := List.nodup_iff_injective_get.mp menu_nodup.2 (congrArg Subtype.val h)
      exact Fin.ext (congrArg Fin.val g)
    · rintro ⟨w,hw⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
      exact ⟨⟨i.val,by rw [←menu_lengths.2]; exact i.isLt⟩,rfl⟩)

def fullPointEquiv : Col true ≃ X 6 :=
  Equiv.ofBijective (fun c => point true c.1 c.2) (by
    constructor
    · intro a b h
      exact (point_bijective true).injective (Subtype.ext h)
    · intro x
      obtain ⟨c,h⟩ := (point_bijective true).surjective ⟨x,Or.inl rfl⟩
      exact ⟨c,congrArg Subtype.val h⟩)

def fullColEquiv : Fin 64 ≃ Col true :=
  (Equiv.ofBijective decode decode_bijective).trans fullPointEquiv.symm

def fullRowEquiv : (Fin 79 × (Fin 7 × Fin 7)) ≃ Grid.Row true where
  toFun x := (x.2.1,fullWordEquiv x.1,x.2.2)
  invFun x := (fullWordEquiv.symm x.2.1,x.1,x.2.2)
  left_inv x := by simp
  right_inv x := by simp

theorem fullA_endpoint (b k : ℝ) (nk : k ≠ 0) (w : Fin 79) (i : Fin 64) (y : Fin 7 × Fin 7) :
    fullA b k nk w i y =
      endpoint b k nk true (fullRowEquiv (w,y)) (fullColEquiv i) := by
  change _ = likelihood b k nk y.1 (fullWord w) y.2
    (fullPointEquiv (fullPointEquiv.symm (decode i)))
  rw [Equiv.apply_symm_apply]
  rfl

end Kinetic.Uniform.Grid.Fast.VI
