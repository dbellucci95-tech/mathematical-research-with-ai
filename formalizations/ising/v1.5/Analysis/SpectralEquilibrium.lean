import Spectral
import IsingPaper.Descent

noncomputable section
namespace Kinetic
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {L : List (X n)}

def innerG (r : Rates) (f g : Vec n ℝ) := ∑ x, gibbs r x * f x * g x

def pkp (L : List (X n)) (K : Mat n ℝ) :=
  product realOps L (average realOps) (product realOps L K (average realOps))

def joint (r : Rates) (L : List (X n)) (K : Mat n ℝ) (f g : Vec n ℝ) :=
  innerG r f (act realOps L K g)

theorem innerG_comm (r : Rates) (f g : Vec n ℝ) : innerG r f g = innerG r g f :=
  Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem innerG_move (r : Rates) (l : StateList L) (K : Mat n ℝ) (f g : Vec n ℝ) :
    innerG r f (act realOps L K g) = innerG r (act realOps L (adjoint r K) f) g := by
  simp only [innerG, act, sum_eq_Finset L l, adjoint]
  simp only [realOps,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have gi := (gibbs_pos r i).ne'
  field_simp
  ring

theorem adjoint_avg (r : Rates) :
    adjoint r (average realOps : Mat n ℝ) = average realOps := by
  funext i j
  have eq : reflect j = i ↔ reflect i = j :=
    ⟨fun h => by rw [← h,refl_refl],fun h => by rw [← h,refl_refl]⟩
  rw [adjoint]
  have symm : average realOps j i = average realOps i j := by simp only [average,eq,eq_comm (a:=j)]; split_ifs <;> rfl
  rw [symm,div_eq_iff (gibbs_pos r i).ne',mul_comm]
  by_cases e : j = i
  · rw [e]
  by_cases d : reflect i = j
  · rw [← d,gibbs_reflect]
  simp [average,d,Ne.symm e,realOps]

theorem test_entry (r : Rates) (l : StateList L) (K : Mat n ℝ) (x y : X n) :
    joint r L K (point realOps x) (point realOps y) = gibbs r x * K x y := by
  simp only [joint,innerG,point,act,sum_eq_Finset L l]
  simp [realOps]

theorem joint_injective (r : Rates) (l : StateList L) (K H : Mat n ℝ) :
    (∀ f g, joint r L K f g = joint r L H f g) ↔ K = H := by
  constructor
  · intro h
    funext x y
    have e := h (point realOps x) (point realOps y)
    rw [test_entry r l,test_entry r l] at e
    exact mul_left_cancel₀ (gibbs_pos r x).ne' e
  · rintro rfl _ _
    rfl

theorem test_avg (r : Rates) (l : StateList L) (K : Mat n ℝ) (f g : Vec n ℝ) :
    joint r L (pkp L K) f g =
    joint r L K (act realOps L (average realOps) f) (act realOps L (average realOps) g) := by
  unfold pkp joint
  rw [actProd laws,actProd laws,innerG_move r l,adjoint_avg]

theorem pkp_detect (r : Rates) (l : StateList L) (K H : Mat n ℝ) :
    (∀ f g, Ising.Symmetric f → Ising.Symmetric g → joint r L K f g = joint r L H f g) ↔
      pkp L K = pkp L H := by
  rw [← joint_injective r l]
  constructor
  · intro h f g
    rw [test_avg r l,test_avg r l]
    exact h _ _ (avgEven laws l _) (avgEven laws l _)
  · intro h f g hf hg
    have e := h f g
    rwa [test_avg r l,test_avg r l,(avgFixed laws l f).mpr hf,(avgFixed laws l g).mpr hg] at e

theorem innerG_equalizer (r : Rates) (u v : Vec n ℝ) :
    linearSpace realOps (fun f => innerG r f u = innerG r f v) := by
  refine ⟨?_,?_,?_⟩
  · simp [realOps,innerG]
  · intro f g hf hg
    simp only [realOps,innerG,mul_add,add_mul,Finset.sum_add_distrib] at *
    rw [hf,hg]
  · intro a f hf
    have eq (w : Vec n ℝ) : innerG r (fun x => a * f x) w = a * innerG r f w := by
      simp only [innerG,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    exact (eq u).trans ((congrArg (a * ·) hf).trans (eq v).symm)

def equalTests (r : Rates) (L : List (X n)) (obs : X n → Int) (T U V : Mat n ℝ) (b : Bool)
    (K H : Mat n ℝ) :=
  ∀ f g, History realOps L obs T U V b f → History realOps L obs T U V b g →
    joint r L K f g = joint r L H f g

theorem equalTests_iff (r : Rates) (l : StateList L) (obs : X n → Int)
    (T U V : Mat n ℝ) (b : Bool) (K H : Mat n ℝ) :
    equalTests r L obs T U V b K H ↔
    ∀ f g, Likelihood realOps L obs T U V b f → Likelihood realOps L obs T U V b g →
      joint r L K f g = joint r L H f g := by
  constructor
  · intro a f g hf hg
    apply hf _ (innerG_equalizer r (act realOps L K g) (act realOps L H g))
    intro p hp
    rw [innerG_move r l,innerG_move r l,innerG_comm,innerG_comm _ (act _ _ _ _)]
    apply hg _ (innerG_equalizer r _ _)
    intro q hq
    have e := a p q hp hq
    unfold joint at e
    rwa [innerG_move r l,innerG_move r l,innerG_comm,innerG_comm _ (act _ _ _ _)] at e
  · intro a f g hf hg
    exact a f g (fun _ _ h => h f hf) (fun _ _ h => h g hg)

theorem equilibrium_tests (hn : 6 ≤ n) (r : Rates) (l : StateList L) {obs : X n → Int}
    {T U Q : Mat n ℝ} (h : LocalInputs realOps laws.toCoordinates L obs T U Q) (V K H : Mat n ℝ) :
    (equalTests r L obs T U V false K H ↔ pkp L K = pkp L H) ∧
    (¬ Descends realOps L V → (equalTests r L obs T U V true K H ↔ K = H)) := by
  obtain ⟨_,e,d⟩ := localLikelihood (t:=laws) hn l h V
  constructor
  · rw [equalTests_iff r l,← pkp_detect r l]
    simp only [e]
  · intro bad
    rw [descentGoal n ℝ realOps laws L l V] at bad
    rw [equalTests_iff r l,← joint_injective r l]
    simp [d,bad]
end Kinetic
