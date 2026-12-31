import LayerGrowth
import LayerOperational
import SpectralCount
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} {L : List (X n)} {T U K : Mat n ℝ}

theorem evenHorizon (hn : 6 ≤ n) (l : StateList L)
    (e : ∀ f, Likelihood realOps L sensor T U K false f ↔ Symmetric f) :
    space L T U K false (dplus n - n - 1) = evenSpace n := by
  refine saturate _ _ (inc L T U K false) (fun _ _ h => (e _).mp (space_like h)) ?_ _ ?_
  · intro j eq f hf
    exact plateau eq (by simp) ((e _).mpr hf)
  rw [initial_dimension l,even_dimension hn]
  unfold dplus; omega

theorem fullHorizon (hn : 6 ≤ n) (l : StateList L)
    (e : ∀ f, Likelihood realOps L sensor T U K false f ↔ Symmetric f)
    (v : ∀ f, Likelihood realOps L sensor T U K true f) (ne : ¬ Descends realOps L K) :
    space L T U K true (2^n - n - 1) = ⊤ := by
  let m := dplus n - n - 1
  let V := fun j => space L T U K true (m + 1 + j)
  have suff : space L T U K false m = evenSpace n := evenHorizon hn l e
  have move (f) (hf : Ising.Symmetric f) : act realOps L K f ∈ V 0 := by
    have hf' : f ∈ space L T U K false m := by rw [suff]; exact hf
    exact liftAct (fun _ => Bounded.insert) hf'
  have strict : evenSpace n < V 0 := by
    apply lt_of_le_of_ne
    · rw [← suff]
      exact (allowSpace L T U K m).trans (inc L T U K true (by omega : m ≤ m+1+0))
    intro eq
    apply ne
    apply (descentGoal n ℝ realOps laws L l K).mpr
    intro f hf
    have p := move f hf
    rw [← eq] at p
    exact p
  have r : Module.finrank ℝ (evenSpace n) = dplus n := even_dimension hn
  have top : Module.finrank ℝ (⊤ : Submodule ℝ (X n → ℝ)) = 2^n := by
    rw [finrank_top,Module.finrank_pi]
    simp [Fintype.card_fun,X]
  have lt := Submodule.finrank_lt_finrank_of_lt strict
  have le : Module.finrank ℝ (V 0) ≤ 2^n := by
    rw [← top]; exact Submodule.finrank_mono le_top
  have lower : n+1 ≤ dplus n := by
    have d := Submodule.finrank_mono (inc L T U K false (Nat.zero_le m))
    rw [initial_dimension l,suff,r] at d
    exact d
  let w := 2^n - dplus n - 1
  have it : dplus n < 2^n := by rw [← r,← top]; exact lt_of_lt_of_le lt (Submodule.finrank_mono le_top)
  have step : m+1+w = 2^n-n-1 := by unfold m w; omega
  rw [← step]
  have mono : Monotone V := fun _ _ h => inc L T U K true (Nat.add_le_add_left h _)
  apply saturate V _ mono (fun _ => le_top)
  · intro j eq f _
    apply plateau (j:=m+1+j) eq _ (v _)
    intro _ g hg
    have hey := (e g).mp (fun _ _ z => z _ hg)
    exact mono (Nat.zero_le j) (move g hey)
  rw [top]
  unfold w
  omega

theorem horizons (h : MainEquality) : Horizons := by
  intro n inst hn r ε τ he ne ht L l T U K
  have t := (operational h n hn r ε τ he ne ht L l).2.1 K
  refine ⟨initial_dimension l T U K,?_,fun d =>
    fullHorizon hn l t.1 (fun f => (t.2.1 f).mpr (.inr d)) d⟩
  intro f
  rw [evenHorizon (T:=T) (U:=U) hn l t.1]
  rfl
end Kinetic.Layer
