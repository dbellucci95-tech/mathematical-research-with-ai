import Model
/-! Full finite paths, readouts, and endpoint perturbation in the unhalved ℓ¹ norm. -/
noncomputable section
namespace SCV.Path
open Finset
open scoped Classical
variable {A X Y : Type} [Fintype X] [Fintype Y]

/-- At each step the letter specifies a row-stochastic transition. -/
def Stochastic (K : A → X → X → ℝ) :=
  ∀ a i, (∀ j, 0 ≤ K a i j) ∧ (∑ j, K a i j) = 1

/-- The initial state is fixed. A path specifies every subsequent state, in time order. -/
def mass (K : A → X → X → ℝ) : (w : List A) → X → (Fin w.length → X) → ℝ
  | [], _, _ => 1
  | a :: w, i, v => K a i (v (0 : Fin (w.length+1))) * mass K w (v (0 : Fin (w.length+1))) (Fin.tail v)

def terminal : (w : List A) → X → (Fin w.length → X) → X
  | [], i, _ => i
  | _ :: w, _, v => terminal w (v (0 : Fin (w.length+1))) (Fin.tail v)

theorem split_sum {n : ℕ} (f : (Fin (n+1) → X) → ℝ) :
    ∑ v, f v = ∑ j : X, ∑ u : Fin n → X, f (Fin.cons j u) := by
  let e := Fin.consEquiv (n:=n) (fun _ => X)
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl), Fintype.sum_prod_type]
  rfl

variable {K H : A → X → X → ℝ}

theorem mass_nn (h : Stochastic K) (w : List A) (i : X) (v : Fin w.length → X) :
    0 ≤ mass K w i v := by
  induction w generalizing i with
  | nil => simp [mass]
  | cons a w ih => exact mul_nonneg ((h a i).1 _) (ih _ _)

theorem mass_sum (h : Stochastic K) (w : List A) (i : X) :
    ∑ v, mass K w i v = 1 := by
  induction w generalizing i with
  | nil => simp [mass]
  | cons a w ih =>
    erw [split_sum (X:=X) (n:=w.length)]
    simp only [mass,Fin.cons_zero,Fin.tail_cons,← mul_sum,ih,mul_one]
    exact (h a i).2

theorem trajectory (p : Stochastic K) (q : Stochastic H) (d : ℝ)
    (bound : ∀ a i, ∑ j, |K a i j - H a i j| ≤ d) (w : List A) (i : X) :
    ∑ v, |mass K w i v - mass H w i v| ≤ (w.length : ℝ) * d := by
  induction w generalizing i with
  | nil => simp [mass]
  | cons a w ih =>
    erw [split_sum (X:=X) (n:=w.length)]
    simp only [mass,Fin.cons_zero,Fin.tail_cons]
    have step (j : X) (u : Fin w.length → X) :
        |K a i j * mass K w j u - H a i j * mass H w j u| ≤
        |K a i j - H a i j| * mass K w j u +
          H a i j * |mass K w j u - mass H w j u| := by
      rw [show K a i j * mass K w j u - H a i j * mass H w j u =
        (K a i j - H a i j) * mass K w j u + H a i j * (mass K w j u - mass H w j u) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (mass_nn p w j u),abs_of_nonneg ((q a i).1 j)]
    have row (j : X) :
        (∑ u, |K a i j * mass K w j u - H a i j * mass H w j u|) ≤
          |K a i j - H a i j| + H a i j * (w.length * d) := by
      refine (sum_le_sum (fun u _ => step j u)).trans ?_
      rw [sum_add_distrib,← mul_sum,← mul_sum,mass_sum p,mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih j) ((q a i).1 j))
    refine (sum_le_sum (fun j _ => row j)).trans ?_
    rw [sum_add_distrib,← sum_mul,(q a i).2,one_mul,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm _ d]
    exact add_le_add (bound a i) le_rfl

/-- Deterministic readouts sum the mass of each fibre. -/
def readout (f : X → Y) (p : X → ℝ) (y : Y) := ∑ x, if f x = y then p x else 0

theorem contract (f : X → Y) (p q : X → ℝ) :
    ∑ y, |readout f p y - readout f q y| ≤ ∑ x, |p x - q x| := by
  have one (y : Y) : |readout f p y - readout f q y| ≤
      ∑ x, if f x = y then |p x - q x| else 0 := by
    unfold readout
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun x _ => by by_cases h : f x = y <;> simp [h]
  refine (sum_le_sum (fun y _ => one y)).trans ?_
  rw [sum_comm]
  simp

theorem history (p : Stochastic K) (q : Stochastic H) (τ δ : ℝ)
    (bound : ∀ a i, ∑ j, |K a i j - H a i j| ≤ τ * δ)
    (w : List A) (i : X) (f : (Fin w.length → X) → Y) :
    ∑ y, |readout f (mass K w i) y - readout f (mass H w i) y| ≤
      w.length * (τ * δ) :=
  (contract f _ _).trans (trajectory p q _ bound w i)

theorem endpoint (p : Stochastic K) (q : Stochastic H) (τ δ : ℝ)
    (bound : ∀ a i, ∑ j, |K a i j - H a i j| ≤ τ * δ)
    (w : List A) (i : X) (sensor : X → Y) :
    let f := sensor ∘ terminal w i
    ∑ y, |readout f (mass K w i) y - readout f (mass H w i) y| ≤
      w.length * (τ * δ) :=
  history p q τ δ bound w i _

omit [Fintype Y] in
/-- The path marginal equals the ordered matrix product applied to the terminal indicator. -/
theorem marginal [DecidableEq X] (M : A → Matrix X X ℝ) (w : List A) (i : X)
    (sensor : X → Y) (y : Y) :
    readout (sensor ∘ terminal w i) (mass (fun a x z => M a x z) w i) y =
      (w.map M).prod.mulVec (fun z => if sensor z = y then 1 else 0) i := by
  induction w generalizing i with
  | nil => simp [readout,mass,terminal]
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,← Matrix.mulVec_mulVec]
    unfold readout
    erw [split_sum (X:=X) (n:=w.length)]
    rw [Matrix.mulVec,dotProduct]
    apply sum_congr rfl
    intro j _
    rw [← ih]
    unfold readout
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    simp only [Function.comp_apply,terminal,mass,Fin.cons_zero,Fin.tail_cons,mul_ite,mul_zero]

/-- Unhalved ℓ¹ over all terminal outcomes, including the empty word. -/
theorem endpoint_matrix [DecidableEq X] (M N : A → Matrix X X ℝ)
    (p : Stochastic (fun a x z => M a x z)) (q : Stochastic (fun a x z => N a x z))
    (τ δ : ℝ) (bound : ∀ a i, ∑ j, |M a i j - N a i j| ≤ τ * δ)
    (w : List A) (i : X) (sensor : X → Y) :
    ∑ y, |(w.map M).prod.mulVec (fun z => if sensor z = y then 1 else 0) i -
           (w.map N).prod.mulVec (fun z => if sensor z = y then 1 else 0) i| ≤
      w.length * (τ * δ) := by
  simp_rw [← marginal]
  exact endpoint p q τ δ bound w i sensor

/-- The extra initial-count coordinate is concentrated on a single row block. -/
theorem endpoint_pair [DecidableEq X] (M N : A → Matrix X X ℝ)
    (p : Stochastic (fun a x z => M a x z)) (q : Stochastic (fun a x z => N a x z))
    (τ δ : ℝ) (bound : ∀ a i, ∑ j, |M a i j - N a i j| ≤ τ * δ)
    (w : List A) (i : X) (sensor : X → Y) :
    ∑ y : Y × Y, |(if sensor i = y.1 then
        (w.map M).prod.mulVec (fun z => if sensor z = y.2 then 1 else 0) i else 0) -
        (if sensor i = y.1 then
        (w.map N).prod.mulVec (fun z => if sensor z = y.2 then 1 else 0) i else 0)| ≤
      w.length * (τ * δ) := by
  rw [Fintype.sum_prod_type,sum_comm]
  refine le_trans (sum_le_sum fun y _ => ?_) (endpoint_matrix M N p q τ δ bound w i sensor)
  rw [sum_eq_single (sensor i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- A common stochastic confusion channel acting on an entire path also contracts. -/
theorem confusion (p q : X → ℝ) (R : X → Y → ℝ) (nn : ∀ x y, 0 ≤ R x y)
    (norm : ∀ x, ∑ y, R x y = 1) :
    ∑ y, |(∑ x, p x * R x y) - ∑ x, q x * R x y| ≤ ∑ x, |p x - q x| := by
  have one (y : Y) : |(∑ x, p x * R x y) - ∑ x, q x * R x y| ≤
      ∑ x, |p x - q x| * R x y := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun x _ => by rw [← sub_mul,abs_mul,abs_of_nonneg (nn x y)]
  refine (sum_le_sum (fun y _ => one y)).trans ?_
  rw [sum_comm]
  simp only [← mul_sum,norm,mul_one,le_refl]
end SCV.Path
