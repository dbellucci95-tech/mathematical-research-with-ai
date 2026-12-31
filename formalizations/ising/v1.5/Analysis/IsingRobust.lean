import IsingMargin
import IsingStability
import IsingPath

noncomputable section
namespace SCV.Stat.Calibration
open Ising Kinetic Kinetic.Layer.TV
open scoped Classical
variable {n : ℕ} {W A D Y : Type} [Fintype W] [Fintype D] [Fintype Y]

def transition (G : A → MatR n) (τ : ℝ) (a : A) := NormedSpace.exp ℝ (τ • G a)

def endpointL (G : A → MatR n) (τ : ℝ) (w : W → List A) (s : X n → Y) (i : D → X n)
    (u : W) (d : D) (y : Y × Y) :=
  if s (i d) = y.1 then ((w u).map (transition G τ)).prod.mulVec
    (fun z => if s z = y.2 then 1 else 0) (i d) else 0

omit [Fintype W] [Fintype D] [Fintype Y] in
theorem kernel_markov (G : A → MatR n) (hg : ∀ a, Gen (G a)) (τ : ℝ) (h : 0 ≤ τ) :
    SCV.Path.Stochastic (fun a x y => transition G τ a x y) := by
  intro a i
  constructor
  · intro j
    exact exp_nonneg _ (fun x y ne => mul_nonneg h ((hg a).1 x y ne)) i j
  · apply exp_rows
    intro x
    simp [← Finset.mul_sum,(hg a).2 x]

theorem endpoint_bound [Nonempty W] (G H : A → MatR n) (g : ∀ a, Gen (G a)) (h : ∀ a, Gen (H a))
    (τ δ : ℝ) (ht : 0 ≤ τ) (hd : 0 ≤ δ)
    (diff : ∀ a x, ∑ y, |G a x y - H a x y| ≤ δ)
    (w : W → List A) (len : ∀ u, (w u).length ≤ 4) (s : X n → Y) (i : D → X n) :
    op (endpointL G τ w s i - endpointL H τ w s i) ≤ Real.sqrt (Fintype.card D) * (4*τ*δ) := by
  apply normalized_bound _ _ (by positivity)
  intro u d
  have b := SCV.Path.endpoint_pair (transition G τ) (transition H τ)
    (kernel_markov G g τ ht) (kernel_markov H h τ ht) τ δ
    (fun a x => generator_stability (g a) (h a) _ _ ht (diff a) x) (w u) (i d) s
  refine b.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast len u) (mul_nonneg ht hd)
end SCV.Stat.Calibration
