import SpectralLaws
noncomputable section
namespace Kinetic.Uniform
open Ising
open scoped Classical
def coeff (u : ℝ) (j : ℕ) := u^j / (j.factorial : ℝ)
def trunc (u : ℝ) (N : ℕ) := ∑ j ∈ Finset.range N, coeff u j
def delta (u : ℝ) (N : ℕ) := coeff u N / (1 - u / (N+1))

theorem coeff_nonneg {u : ℝ} (p : 0 ≤ u) (j : ℕ) : 0 ≤ coeff u j :=
  div_nonneg (pow_nonneg p _) (Nat.cast_nonneg _)

theorem coeff_sum (u : ℝ) : HasSum (coeff u) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [smul_eq_mul,coeff,div_eq_mul_inv,mul_comm] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) u)

theorem coeff_shift {u : ℝ} (p : 0 ≤ u) (N j : ℕ) :
    coeff u (j+N) ≤ coeff u N * (u / (N+1)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have eq (k : ℕ) : coeff u (k+1) = coeff u k * (u/(k+1)) := by
      simp only [coeff,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      rw [div_mul_div_comm,mul_comm ((k:ℝ)+1)]
    rw [show j.succ+N=j+N+1 by omega,eq,pow_succ,← mul_assoc]
    have d : 0 < (N:ℝ)+1 := by positivity
    have le : (N:ℝ)+1 ≤ ↑(j+N)+1 := by exact_mod_cast (show N+1 ≤ j+N+1 by omega)
    exact mul_le_mul ih (div_le_div_of_nonneg_left p d le) (div_nonneg p (d.le.trans le))
      (mul_nonneg (coeff_nonneg p _) (pow_nonneg (div_nonneg p d.le) _))

theorem first_le {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) (p : ∀ j, 0 ≤ f j) (N : ℕ) :
    ∑ j ∈ Finset.range N, f j ≤ a := by
  have e := h.summable.sum_add_tsum_nat_add N
  rw [h.tsum_eq] at e
  exact e ▸ le_add_of_nonneg_right (tsum_nonneg (fun j => p (j+N)))

theorem missing {u : ℝ} (p : 0 ≤ u) (N : ℕ) (h : u < N+1) :
    1 - Real.exp (-u) * trunc u N ≤ delta u N := by
  let q := u / ((N:ℝ)+1)
  have d : 0 < (N:ℝ)+1 := by positivity
  have q0 : 0 ≤ q := div_nonneg p d.le
  have q1 : q < 1 := (div_lt_one d).mpr h
  have g := (hasSum_geometric_of_lt_one q0 q1).mul_left (coeff u N)
  have sm := (summable_nat_add_iff N).mpr (coeff_sum u).summable
  have tail : ∑' j, coeff u (j+N) ≤ delta u N := by
    have m := sm.tsum_le_tsum (coeff_shift p N) g.summable
    rwa [g.tsum_eq,←div_eq_mul_inv] at m
  have T : Real.exp u - trunc u N ≤ delta u N := by
    have z := (coeff_sum u).summable.sum_add_tsum_nat_add N
    rw [(coeff_sum u).tsum_eq] at z
    rw [← z, trunc,add_sub_cancel_left]
    exact tail
  have pos : 0 ≤ Real.exp u - trunc u N :=
    sub_nonneg.mpr (first_le (coeff_sum u) (coeff_nonneg p) N)
  have e := mul_le_of_le_one_left pos (Real.exp_le_one_iff.mpr (neg_nonpos.mpr p))
  rw [mul_sub,← Real.exp_add,neg_add_cancel,Real.exp_zero] at e
  exact e.trans T

theorem numerical : 2*delta (51/20) 33 + (2*64*32+33+64)/(10:ℝ)^24 < 4200/(10:ℝ)^24 := by
  norm_num [delta, coeff, Nat.factorial]

variable {α : Type} [Fintype α] [DecidableEq α]

def step (A : Matrix α α ℝ) := 1 + ((1:ℝ)/17) • A

theorem uniformization (A : Matrix α α ℝ) (x y : α) :
    HasSum (fun j => Real.exp (-(51/20)) * (coeff (51/20) j * (step A ^ j) x y))
      (NormedSpace.exp ℝ (((3:ℝ)/20) • A) x y) := by
  let u := (51:ℝ)/20
  have E := (exp_entry (u • step A) x y).mul_left (Real.exp (-u))
  have D : u • step A = ((3:ℝ)/20) • A + u • (1 : Matrix α α ℝ) := by
    rw [step,smul_add,smul_smul,add_comm]
    norm_num [u]
  have C : Commute (((3:ℝ)/20) • A) (u • (1 : Matrix α α ℝ)) :=
    (Commute.one_right _).smul_right _
  have K : NormedSpace.exp ℝ (u • step A) x y =
      NormedSpace.exp ℝ (((3:ℝ)/20) • A) x y * Real.exp u := by
    rw [D, Matrix.exp_add_of_commute ℝ _ _ C]
    rw [show (1 : Matrix α α ℝ) = Matrix.diagonal (fun _ => 1) from Matrix.diagonal_one.symm,
      diag_exp,Matrix.mul_diagonal,mul_one]
  rw [K,mul_left_comm,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at E
  have eq (j : ℕ) : (j.factorial:ℝ)⁻¹ * ((u • step A)^j) x y =
      coeff u j * (step A ^ j) x y := by
    rw [smul_pow,Matrix.smul_apply,smul_eq_mul,coeff,div_eq_mul_inv]
    ring
  simp only [eq] at E
  exact E

def Markov (P : Matrix α α ℝ) := (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y, P x y = 1)

theorem markov_pow {P : Matrix α α ℝ} (p : Markov P) (j : ℕ) : Markov (P^j) := by
  induction j with
  | zero =>
    rw [pow_zero]
    constructor
    · intro x y
      rw [Matrix.one_apply]
      split <;> simp
    · intro x
      simp [Matrix.one_apply]
  | succ j ih =>
    rw [pow_succ]
    constructor
    · intro x y
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih.1 x z) (p.1 z y)
    · intro x
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,p.2,mul_one,ih.2]

def num (P : Matrix α α ℝ) (N : ℕ) (x y : α) :=
  ∑ j ∈ Finset.range N, coeff (51/20) j * (P ^ j) x y
def approx (P : Matrix α α ℝ) (N : ℕ) (x y : α) := num P N x y / trunc (51/20) N

theorem num_nonneg {P : Matrix α α ℝ} (p : Markov P) (N : ℕ) (x y : α) :
    0 ≤ num P N x y :=
  Finset.sum_nonneg fun j _ => mul_nonneg (coeff_nonneg (by norm_num) _) ((markov_pow p j).1 x y)

theorem num_rows {P : Matrix α α ℝ} (p : Markov P) (N : ℕ) (x : α) :
    ∑ y, num P N x y = trunc (51/20) N := by
  unfold num
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,fun j => (markov_pow p j).2 x,mul_one]
  rfl

theorem trunc_pos {N : ℕ} (h : 0 < N) : 0 < trunc (51/20) N := by
  have t := Finset.single_le_sum (f:=coeff (51/20)) (s:=Finset.range N)
    (fun j _ => coeff_nonneg (by norm_num) j) (Finset.mem_range.mpr h)
  exact lt_of_lt_of_le (by norm_num [coeff]) t

theorem approx_stochastic {P : Matrix α α ℝ} (p : Markov P) {N : ℕ} (h : 0 < N) :
    Markov (Matrix.of (approx P N)) := by
  refine ⟨fun x y => div_nonneg (num_nonneg p N x y) (trunc_pos h).le,?_⟩
  intro x
  simp only [Matrix.of_apply,approx,← Finset.sum_div,num_rows p,div_self (trunc_pos h).ne']

theorem approximation {A : Matrix α α ℝ} (p : Markov (step A))
    (h : Markov (NormedSpace.exp ℝ (((3:ℝ)/20) • A))) (x : α) :
    (∑ y, |NormedSpace.exp ℝ (((3:ℝ)/20) • A) x y - approx (step A) 33 x y|) ≤
      2 * delta (51/20) 33 := by
  let T := NormedSpace.exp ℝ (((3:ℝ)/20) • A)
  let C := approx (step A) 33
  let B := fun y => Real.exp (-(51/20)) * num (step A) 33 x y
  have pos : 0 ≤ (51:ℝ)/20 := by norm_num
  have hT (y : α) : B y ≤ T x y := by
    have e := first_le (uniformization A x y)
      (fun j => mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (coeff_nonneg pos _) ((markov_pow p j).1 x y))) 33
    rwa [← Finset.mul_sum] at e
  have hC (y : α) : B y ≤ C x y := by
    unfold B C approx
    rw [le_div_iff₀ (trunc_pos (by decide : 0 < 33)),mul_right_comm]
    have s := first_le (coeff_sum (51/20)) (coeff_nonneg pos) 33
    have t : Real.exp (-(51/20)) * trunc (51/20) 33 ≤ 1 := by
      have m := mul_le_mul_of_nonneg_left s (Real.exp_pos (-(51/20))).le
      rwa [← Real.exp_add,neg_add_cancel,Real.exp_zero] at m
    exact mul_le_of_le_one_left (num_nonneg p 33 x y) t
  have one : ∑ y, C x y = 1 := (approx_stochastic p (by decide : 0 < 33)).2 x
  have two : ∑ y, T x y = 1 := h.2 x
  have rem : 1 - ∑ y, B y ≤ delta (51/20) 33 := by
    unfold B
    rw [← Finset.mul_sum,num_rows p]
    exact missing pos 33 (by norm_num)
  have bd (y : α) : |T x y - C x y| ≤ (T x y - B y) + (C x y - B y) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr (hT y)),← abs_of_nonneg (sub_nonneg.mpr (hC y)),
      abs_sub_comm (C x y)]
    exact abs_sub_le _ _ _
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun y _ => bd y))
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,one,two,two_mul]
  exact add_le_add rem rem

theorem heat_le (b k : ℝ) (nk : k ≠ 0) (x : X 6) (i : Fin 6) :
    localRate (Kinetics.heat b k nk) x i ≤ 1 := by
  simp only [localRate,Kinetics.heat]
  split <;> exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)

def Profile (w : Fin 6 → ℝ) := w = (fun _ => 1) ∨ w = clock 0 11 ∨ w = clock 1 11

theorem profile_sum (w : Fin 6 → ℝ) (p : Profile w) : (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ 17 := by
  have a (k : Fin 6) : ∑ i, clock k 11 i = 17 := by
    have e (i : Fin 6) : clock k 11 i = 1 + (if i = k then 11 else 0) := by
      unfold clock
      split <;> simp
    simp only [e,Finset.sum_add_distrib]
    norm_num
  rcases p with rfl|rfl|rfl
  · norm_num
  · exact ⟨clock_nonneg 0 11 (by norm_num),(a 0).le⟩
  · exact ⟨clock_nonneg 1 11 (by norm_num),(a 1).le⟩

theorem step_markov (b k : ℝ) (nk : k ≠ 0) (w : Fin 6 → ℝ) (p : Profile w) :
    Markov (step (Matrix.of (Q (Kinetics.heat b k nk) w))) := by
  let r := Kinetics.heat b k nk
  obtain ⟨hw,sw⟩ := profile_sum w p
  constructor
  · intro x y
    simp only [step,Matrix.add_apply,Matrix.one_apply, Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
    by_cases xy : x = y
    · subst y
      rw [Q,if_pos rfl,if_pos rfl]
      have e : ∑ i, w i * localRate r x i ≤ 17 := by
        exact (Finset.sum_le_sum (s:=Finset.univ)
          (fun i _ => mul_le_of_le_one_right (hw i) (heat_le b k nk x i))).trans sw
      unfold r at e
      linarith
    rw [Q,if_neg xy,if_neg xy,zero_add]
    apply mul_nonneg (by norm_num)
    refine Finset.sum_nonneg fun i _ => ?_
    split
    · exact mul_nonneg (hw i) (local_pos r x i).le
    · exact le_rfl
  · intro x
    simp only [step,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,
      Finset.sum_add_distrib,← Finset.mul_sum,q_row_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      mul_zero,add_zero]

theorem design_tail (b k : ℝ) (nk : k ≠ 0) (w : Fin 6 → ℝ) (p : Profile w) :
    let r := Kinetics.heat b k nk
    let P := step (Matrix.of (Q r w))
    let S := sample r w (3/20)
    Markov P ∧ Markov (Matrix.of (approx P 33)) ∧
    (∀ x y, HasSum (fun j => Real.exp (-(51/20)) * (coeff (51/20) j * (P ^ j) x y)) (S x y)) ∧
    (∀ x, ∑ y, |S x y - approx P 33 x y| ≤ 2 * delta (51/20) 33) := by
  intro r P S
  have u := step_markov b k nk w p
  have v := sample_stochastic r w (profile_sum w p).1 (3/20) (by norm_num)
  exact ⟨u,approx_stochastic u (by decide),uniformization _,approximation u v⟩

def rationalRate (B C : ℚ) (x : X 6) (i : Fin 6) :=
  let odds := if x (i-1) then (if x (i+1) then B*C else B)
    else (if x (i+1) then B else B/C)
  let c := (1+odds)⁻¹
  if x i then c else 1-c

theorem rate_cast (b k : ℝ) (nk : k ≠ 0) (B C : ℚ)
    (hb : Real.exp (2*b) = B) (hk : Real.exp (4*k) = C) (x : X 6) (i : Fin 6) :
    (rationalRate B C x i : ℝ) = localRate (Kinetics.heat b k nk) x i := by
  obtain ⟨neg,zero,pos,d⟩ := Kinetics.heat_fields b k nk hb hk
  unfold rationalRate localRate
  cases a : x (i-1) <;> cases v : x (i+1) <;> cases u : x i <;>
    norm_num [t,s,neg,zero,pos,d]

def rationalQ (B C : ℚ) (w : Fin 6 → ℚ) : Matrix (X 6) (X 6) ℚ :=
  Matrix.of fun x y => if x = y then -(∑ i, w i * rationalRate B C x i)
    else ∑ i, if changes x y i then w i * rationalRate B C x i else 0

def rationalStep (B C : ℚ) (w : Fin 6 → ℚ) : Matrix (X 6) (X 6) ℚ :=
  1 + ((1:ℚ)/17) • rationalQ B C w

theorem q_cast (b k : ℝ) (nk : k ≠ 0) (B C : ℚ)
    (hb : Real.exp (2*b) = B) (hk : Real.exp (4*k) = C) (w : Fin 6 → ℚ) :
    (Rat.castHom ℝ).mapMatrix (rationalQ B C w) =
      Matrix.of (Q (Kinetics.heat b k nk) (fun i => (w i : ℝ))) := by
  apply Matrix.ext
  intro x y
  change (rationalQ B C w x y : ℝ) = Q _ _ x y
  by_cases e : x = y
  · simp [rationalQ,Q,e,rate_cast b k nk B C hb hk]
  simp only [rationalQ,Matrix.of_apply,Q,if_neg e,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [rate_cast b k nk B C hb hk]

theorem step_cast (b k : ℝ) (nk : k ≠ 0) (B C : ℚ)
    (hb : Real.exp (2*b) = B) (hk : Real.exp (4*k) = C) (w : Fin 6 → ℚ) :
    (Rat.castHom ℝ).mapMatrix (rationalStep B C w) =
      step (Matrix.of (Q (Kinetics.heat b k nk) (fun i => (w i : ℝ)))) := by
  rw [rationalStep,map_add,map_one,step,← q_cast b k nk B C hb hk w]
  congr 1
  apply Matrix.ext
  intro x y
  change (((1:ℚ)/17 * rationalQ B C w x y : ℚ) : ℝ) = ((1:ℝ)/17) * (rationalQ B C w x y : ℝ)
  norm_num

def rationalApprox (P : Matrix (X 6) (X 6) ℚ) (x y : X 6) :=
  let c := fun j : ℕ => ((51:ℚ)/20)^j / (j.factorial : ℚ)
  (∑ j ∈ Finset.range 33, c j * (P ^ j) x y) / (∑ j ∈ Finset.range 33, c j)

theorem approx_cast (P : Matrix (X 6) (X 6) ℚ) (x y : X 6) :
    (rationalApprox P x y : ℝ) = approx ((Rat.castHom ℝ).mapMatrix P) 33 x y := by
  have E (j : ℕ) : ((P ^ j) x y : ℝ) = (((Rat.castHom ℝ).mapMatrix P)^j) x y := by
    rw [← map_pow]
    rfl
  simp only [rationalApprox,approx,num,trunc,coeff,Rat.cast_div,Rat.cast_sum,Rat.cast_mul,E,
    Rat.cast_pow,Rat.cast_natCast]
  norm_num

theorem rational_tail (b k : ℝ) (nk : k ≠ 0) (B C : ℚ)
    (hb : Real.exp (2*b) = B) (hk : Real.exp (4*k) = C)
    (w : Fin 6 → ℚ) (p : Profile (fun i => (w i : ℝ))) (x : X 6) :
    (∑ y, |sample (Kinetics.heat b k nk) (fun i => (w i : ℝ)) (3/20) x y -
      (rationalApprox (rationalStep B C w) x y : ℝ)|) ≤ 2 * delta (51/20) 33 := by
  simp only [approx_cast,step_cast b k nk B C hb hk]
  exact (design_tail b k nk _ p).2.2.2 x

theorem concrete_rational_tail (b k : ℝ) (nk : k ≠ 0)
    (param : (Real.exp (2*b) = 3/2 ∧ Real.exp (4*k) = 400) ∨
      (Real.exp (2*b) = 1 ∧ Real.exp (4*k) = 1340))
    (w : Fin 6 → ℚ) (p : Profile (fun i => (w i : ℝ))) :
    ∃ B C : ℚ, ((B = 3/2 ∧ C = 400) ∨ (B = 1 ∧ C = 1340)) ∧
      (Rat.castHom ℝ).mapMatrix (rationalQ B C w) =
        Matrix.of (Q (Kinetics.heat b k nk) (fun i => (w i : ℝ))) ∧
      (∀ x, (∑ y, |sample (Kinetics.heat b k nk) (fun i => (w i : ℝ)) (3/20) x y -
        (rationalApprox (rationalStep B C w) x y : ℝ)|) ≤ 2 * delta (51/20) 33) := by
  rcases param with ⟨hb,hk⟩|⟨hb,hk⟩
  · have a : Real.exp (2*b) = ((3/2:ℚ):ℝ) := by norm_num [hb]
    have c : Real.exp (4*k) = ((400:ℚ):ℝ) := by norm_num [hk]
    exact ⟨3/2,400,Or.inl ⟨rfl,rfl⟩,q_cast b k nk _ _ a c w,rational_tail b k nk _ _ a c w p⟩
  · have a : Real.exp (2*b) = ((1:ℚ):ℝ) := by norm_num [hb]
    have c : Real.exp (4*k) = ((1340:ℚ):ℝ) := by norm_num [hk]
    exact ⟨1,1340,Or.inr ⟨rfl,rfl⟩,q_cast b k nk _ _ a c w,rational_tail b k nk _ _ a c w p⟩
end Kinetic.Uniform
