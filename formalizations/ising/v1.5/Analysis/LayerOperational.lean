import LayerOperationalSpec
import Pulse
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ}

theorem derive_local (h : MainEquality) : LocalRecovery := by
  intro n inst hn r ε τ he ne ht L l
  have g := h n hn r ε τ he ne ht L l
  have q := q_symm (n:=n) r (fun _ => 1) (fun _ => rfl)
  refine ⟨sensor_symm, sample_symm _ _ (fun _ => rfl) τ,
    sample_symm _ _ (clock_symm 0 (by rw [rev_neg,neg_zero]) _) τ,
    q,q_edges _ _ (fun _ => one_pos),(g _).mpr q,?_⟩
  intro a _
  apply (g _).mpr
  apply diagEquivariant
  intro i
  exact congrArg laws.value ((sameReadout (x:=i) (y:=reflect i)).mpr (.inr rfl) a).symm

theorem operational (h : MainEquality) : Operational := by
  intro n inst hn r ε τ he ne ht L l
  have k := derive_local h n hn r ε τ he ne ht L l
  refine ⟨fun M => (sensorGoal n ℝ realOps laws L l sensor _ _ M).trans
    (h n hn r ε τ he ne ht L l M),?_,?_⟩
  · intro K
    have a := (localLikelihood (t:=laws) hn l k K).2
    exact ⟨a.1,fun f => by rw [descentGoal n ℝ realOps laws L l K]; exact a.2 f,
      tomographyGoal n hn ℝ realOps laws L l sensor _ _ _ K k,
      quotientGoal n hn ℝ realOps laws L l sensor _ _ _ K k⟩
  intro δ σ hd nd hs i p q
  have u := tomographyGoal n hn ℝ realOps laws L l sensor _ _ _
    (sample r (clock i δ) σ) k p q
  have v := pulse_descent n hn r δ σ hd nd hs L l i
  dsimp only
  split
  · exact u.2.1 (v.mpr ‹_›)
  · exact u.2.2 (mt v.mp ‹_›)
end Kinetic.Layer
