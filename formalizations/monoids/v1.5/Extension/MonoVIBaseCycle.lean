import MonoidPaper.Elimination

/-! Exactness of the alternating difference and norm on a free cyclic
action. Distance is a countdown to a chosen point of each orbit.
The contractions are integral and are only used on the abelian groups. -/
namespace Mono.Cycle
set_option autoImplicit false
universe u
variable {A : Type u} {x y : List A} {k : Nat}
variable {R : Vert A → Vert A} {d : Vert A → Nat}

def turn (R : Vert A → Vert A) : Nat → Vert A → Vert A
| 0,i => i
| n+1,i => turn R n (R i)

def trail (R : Vert A → Vert A) : Nat → Vert A → Lin (Vert A)
| 0,_ => .zero
| n+1,i => .add (.gen i) (trail R n (R i))

def minus (R : Vert A → Vert A) (i : Vert A) : Lin (Vert A) :=
  .add (.gen i) (.neg (.gen (R i)))

def project (d : Vert A → Nat) (i : Vert A) : Lin (Vert A) :=
  if d i = 0 then .gen i else .zero

def contract (R : Vert A → Vert A) (d : Vert A → Nat) (i : Vert A) :=
  trail R (d i) i

structure Data (x y : List A) (k : Nat) (R : Vert A → Vert A) (d : Vert A → Nat) : Prop where
  respects : ∀ i j, BasisRel x y i j → BasisRel x y (R i) (R j)
  commutes : ∀ l t i, R (act l t i) = act l t (R i)
  period : ∀ i, BasisRel x y (turn R (k+1) i) i
  descends : ∀ i j, BasisRel x y i j → d i = d j
  next : ∀ i, (d i = 0 ∧ d (R i) = k) ∨ d i = d (R i) + 1

theorem minus_eval (f : Vert A → Int) (i : Vert A) :
    (minus R i).eval f = f i - f (R i) := by
  simp only [minus,Lin.eval]
  omega

theorem trail_rotate (R : Vert A → Vert A) (f : Vert A → Int) (i : Vert A) (n : Nat) :
    (trail R n (R i)).eval f = (trail R n i).eval f - f i + f (turn R n i) := by
  induction n generalizing i with
  | zero => simp [trail,Lin.eval,turn] <;> omega
  | succ n ih =>
    simp only [trail,Lin.eval,turn]
    have := ih (R i)
    omega

theorem trail_minus (R : Vert A → Vert A) (f : Vert A → Int) (i : Vert A) (n : Nat) :
    (trail R n i).eval (fun j => (minus R j).eval f) = f i - f (turn R n i) := by
  induction n generalizing i with
  | zero => simp [trail,Lin.eval,turn]
  | succ n ih =>
    rw [trail,Lin.eval,Lin.eval,minus_eval,ih,turn]
    omega

variable (h : Data x y k R d)
include h

theorem norm_rotate {f : Vert A → Int} (hf : Respect (BasisRel x y) f) (i : Vert A) :
    (trail R (k+1) (R i)).eval f = (trail R (k+1) i).eval f := by
  rw [trail_rotate,hf _ _ (h.period i)]
  omega

theorem minus_map : BiMap x y (minus R) := by
  constructor
  · intro i j e f hf
    rw [minus_eval,minus_eval,hf i j e,hf _ _ (h.respects _ _ e)]
  · intro l t i f _
    simp only [minus,action,Lin.eval,Lin.bind,h.commutes]

theorem trail_map (n : Nat) : BiMap x y (trail R n) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    constructor
    · intro i j e f hf
      rw [trail,trail,Lin.eval,Lin.eval,Lin.eval,Lin.eval,hf i j e,
        ih.1 (R i) (R j) (h.respects i j e) f hf]
    · intro l t i f hf
      simp only [trail,Lin.eval,action,Lin.bind,h.commutes]
      rw [ih.2 l t (R i) f hf]
      rfl

theorem contract_respect {f : Vert A → Int} (hf : Respect (BasisRel x y) f) :
    Respect (BasisRel x y) (fun i => (contract R d i).eval f) := by
  intro i j e
  dsimp only [contract]
  rw [h.descends i j e]
  exact (trail_map h _).1 i j e f hf

theorem proj_respect {f : Vert A → Int} (hf : Respect (BasisRel x y) f) :
    Respect (BasisRel x y) (fun i => (project d i).eval f) := by
  intro i j e
  dsimp only [project]
  rw [h.descends i j e]
  split <;> first | exact hf i j e | rfl

theorem contraction_one (f : Vert A → Int) (i : Vert A) :
    (project d i).eval (fun j => (trail R (k+1) j).eval f) =
    f i - (minus R i).eval (fun j => (contract R d j).eval f) := by
  rw [minus_eval]
  unfold contract project
  rcases h.next i with ⟨a,b⟩|e
  · simp only [if_pos a,a,b,trail,Lin.eval,ite_true]
    omega
  · simp only [if_neg (by omega : d i ≠ 0),e,trail,Lin.eval,Nat.add_one_ne_zero,ite_false]
    omega

theorem contract_proj (f : Vert A → Int) (i : Vert A) :
    (contract R d i).eval (fun j => (project d j).eval f) = 0 := by
  unfold contract
  generalize e : d i = n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have u : d (R i) = n := by have := h.next i; omega
    rw [trail,Lin.eval,Lin.eval,project,if_neg (by omega),Lin.eval,ih _ u]
    rfl

theorem contraction_two {f : Vert A → Int} (hf : Respect (BasisRel x y) f) (i : Vert A) :
    (contract R d i).eval (fun j => (minus R j).eval f) =
    f i - (trail R (k+1) i).eval (fun i => (project d i).eval f) := by
  unfold contract
  generalize e : d i = n
  induction n generalizing i with
  | zero =>
    have u : d (R i) = k := by have := h.next i; omega
    have H := contract_proj h f (R i)
    rw [contract,u] at H
    rw [trail,Lin.eval,trail,Lin.eval,Lin.eval,project,if_pos e,Lin.eval,H]
    omega
  | succ n ih =>
    have u : d (R i) = n := by have := h.next i; omega
    have K := ih (R i) u
    rw [norm_rotate h (proj_respect h hf)] at K
    rw [trail,Lin.eval,Lin.eval,minus_eval,K]
    have bridge (a b c : Int) : a - b + (b - c) = a - c := by omega
    exact bridge _ _ _

theorem minus_exact (z : Lin (Vert A)) :
    EqLin (BasisRel x y) (z.bind (minus R)) .zero ↔
      ∃ b : Lin (Vert A), EqLin (BasisRel x y) (b.bind (trail R (k+1))) z := by
  constructor
  · intro p
    refine ⟨z.bind (project d),?_⟩
    intro f hf
    have K := p _ (contract_respect h hf)
    rw [eval_bind,Lin.eval] at K
    rw [eval_bind,eval_bind,funext (contraction_one h f),eval_diff f
      (fun i => (minus R i).eval (fun j => (contract R d j).eval f)),K,Int.sub_zero]
  · rintro ⟨b,hb⟩ f hf
    rw [eval_bind,Lin.eval,← hb _ (fun i j r => (minus_map h).1 i j r f hf),eval_bind]
    refine eval_zero _ b ?_
    intro i
    rw [trail_minus,hf _ _ (h.period i),Int.sub_self]

theorem norm_exact (z : Lin (Vert A)) :
    EqLin (BasisRel x y) (z.bind (trail R (k+1))) .zero ↔
      ∃ b : Lin (Vert A), EqLin (BasisRel x y) (b.bind (minus R)) z := by
  constructor
  · intro p
    refine ⟨z.bind (contract R d),?_⟩
    intro f hf
    have K := p _ (proj_respect h hf)
    rw [eval_bind,Lin.eval] at K
    rw [eval_bind,eval_bind,funext (contraction_two h hf),eval_diff f
      (fun i => (trail R (k+1) i).eval (fun j => (project d j).eval f)),K,Int.sub_zero]
  · rintro ⟨b,hb⟩ f hf
    rw [eval_bind,Lin.eval,← hb _ (fun i j r => (trail_map h _).1 i j r f hf),eval_bind]
    refine eval_zero _ b ?_
    intro i
    rw [minus_eval,norm_rotate h hf,Int.sub_self]
end Mono.Cycle
