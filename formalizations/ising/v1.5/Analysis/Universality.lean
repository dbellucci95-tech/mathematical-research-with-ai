import RadialRecovery
import Pulse
import IsingPaper
noncomputable section
namespace Kinetic
open Ising
theorem local_recovery : LocalRecovery :=
  sampled_layers Layer.constant_case Layer.nonconstant_case
theorem main_equality : MainEquality := from_local local_recovery

section
variable {n : ℕ} [NeZero n] (hn : 6 ≤ n) (r : Rates) (ε τ : ℝ)
  (he : -1 < ε) (ne : ε ≠ 0) (ht : 0 < τ) (L : List (X n)) (l : StateList L)
include hn he ne ht l
local notation "T" => sample r (fun _ => 1) τ
local notation "U" => sample r (clock 0 ε) τ
theorem reflection_commutant (B : Mat n ℝ) :
    MagnetizationAlgebra realOps laws.toCoordinates L sensor T U B ↔
    product realOps L (permutation realOps) B = product realOps L B (permutation realOps) :=
  measuredCommutant (t:=laws) hn l (local_recovery n hn r ε τ he ne ht L l) B
theorem history_span (P : Mat n ℝ) :
    (∀ f, Likelihood realOps L sensor T U P false f ↔ Symmetric f) ∧
    (∀ f, Likelihood realOps L sensor T U P true f ↔ Symmetric f ∨ ¬ Descends realOps L P) := by
  obtain ⟨_,u,v⟩ := localLikelihood (t:=laws) hn l (local_recovery n hn r ε τ he ne ht L l) P
  rw [descentGoal n ℝ realOps laws L l P]
  exact ⟨u,v⟩
theorem identification (P : Mat n ℝ) (p q : Vec n ℝ) :
    (SameHistoryLaw realOps L sensor T U P false p q ↔ mass realOps p = mass realOps q) ∧
    (Descends realOps L P → (SameHistoryLaw realOps L sensor T U P true p q ↔ mass realOps p = mass realOps q)) ∧
    (¬ Descends realOps L P → (SameHistoryLaw realOps L sensor T U P true p q ↔ p = q)) :=
  tomographyGoal n hn ℝ realOps laws L l sensor _ _ _ P (local_recovery n hn r ε τ he ne ht L l) p q
theorem strong_quotient (P : Mat n ℝ) (E : X n → X n → Prop) :
    (Strong realOps L sensor T U E ↔ E = Eq ∨ E = orbit) ∧
    (Strong realOps L sensor T U E ∧ Preserves realOps L P (ConstOn E) ↔
       E = Eq ∨ E = orbit ∧ Descends realOps L P) :=
  quotientGoal n hn ℝ realOps laws L l sensor _ _ _ P (local_recovery n hn r ε τ he ne ht L l) E
end
end Kinetic
#print axioms Kinetic.reflection_commutant
#print axioms Kinetic.identification
#print axioms Kinetic.strong_quotient
