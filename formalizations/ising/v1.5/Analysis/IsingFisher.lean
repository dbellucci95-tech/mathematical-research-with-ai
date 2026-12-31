import IsingPositive
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace SCV.Design
open Ising Kinetic Kinetic.Layer
open scoped Classical
variable {n : ℕ} [NeZero n]

/-- Initial reading k, followed by ordered sampled kernels and readings. -/
def hist (r : Rates) (k : Fin (n+1)) :
    List ((Fin n → ℝ) × ℝ × Fin (n+1)) → X n → ℝ
  | [], x => if countUp x = k then 1 else 0
  | (w,t,j)::p, x => if countUp x = k then
      ∑ y, sample r w t x y * hist r j p y else 0

def valid (p : List ((Fin n → ℝ) × ℝ × Fin (n+1))) :=
  ∀ s ∈ p, (∀ i, 0 < s.1 i) ∧ 0 < s.2.1

theorem hist_pos (r : Rates) (k : Fin (n+1)) (p) (hp : valid p) (x : X n) :
    0 ≤ hist r k p x ∧ (countUp x = k → 0 < hist r k p x) := by
  induction p generalizing k x with
  | nil => simp only [hist]; split <;> simp_all
  | cons s p ih =>
    obtain ⟨w,t,j⟩ := s
    obtain ⟨hw,ht⟩ := hp _ List.mem_cons_self
    have e : valid p := fun s h => hp s (List.mem_cons_of_mem _ h)
    have a : 0 < ∑ y, sample r w t x y * hist r j p y := by
      obtain ⟨y,f⟩ := count_surj j
      exact Finset.sum_pos' (fun z _ => mul_nonneg (sample_positive r w hw t ht x z).le
        (ih j e z).1) ⟨y,Finset.mem_univ _,mul_pos (sample_positive r w hw t ht x y) ((ih j e y).2 f)⟩
    rw [hist]
    split <;> simp_all only [a,a.le,le_refl,implies_true,not_false_eq_true,
      false_implies,and_self,true_and]

variable {Ω W Y : Type} [Fintype Ω] [Fintype W] [Fintype Y]

def likelihood (v f : Ω → ℝ) := ∑ x, v x * f x

theorem positive_outcome (r : Rates) (k : Fin (n+1)) (p) (hp : valid p)
    (μ : X n → ℝ) (pos : ∀ x, 0 < μ x) : 0 < likelihood μ (hist r k p) := by
  obtain ⟨x,h⟩ := count_surj k
  exact Finset.sum_pos' (fun y _ => mul_nonneg (pos y).le (hist_pos r k p hp y).1)
    ⟨x,Finset.mem_univ _,mul_pos (pos _) ((hist_pos r k p hp x).2 h)⟩

def score (μ v f : Ω → ℝ) :=
  deriv (fun t : ℝ => Real.log (likelihood (fun x => μ x + t*v x) f)) 0

theorem score_eq (μ v f : Ω → ℝ) (a : 0 < likelihood μ f) :
    score μ v f = likelihood v f / likelihood μ f := by
  have E (t : ℝ) : likelihood (fun x => μ x + t*v x) f =
      likelihood μ f + t*likelihood v f := by
    simp [likelihood,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have h := (((hasDerivAt_id' (𝕜:=ℝ) (0:ℝ)).mul_const (likelihood v f)).const_add (likelihood μ f))
  have g := h.log (by simpa using a.ne')
  simp only [score,E]
  simpa using g.deriv

theorem fisher_entry (μ v u : Ω → ℝ) (q : W → ℝ) (f : W → Y → Ω → ℝ)
    (h : ∀ w y, 0 < likelihood μ (f w y)) :
    (∑ w, q w * ∑ y, likelihood μ (f w y) * score μ v (f w y) * score μ u (f w y)) =
    ∑ w, q w * ∑ y, likelihood v (f w y)*likelihood u (f w y)/likelihood μ (f w y) := by
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [score_eq _ _ _ (h w y),score_eq _ _ _ (h w y)]
  field_simp [(h w y).ne']
end SCV.Design
