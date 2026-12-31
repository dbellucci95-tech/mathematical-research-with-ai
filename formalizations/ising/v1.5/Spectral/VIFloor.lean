import VIGram0
import VIGram1
import VIGram2
import VIGram3
import VIGram4
import VIGram5
import VIGram6
import VIGram7
import VIMarginBridge
import VIPlusVectors
noncomputable section
namespace Kinetic.Uniform.Grid.Fast.VI
open SCV.Stat.Calibration AuxBound Kinetic.Layer.TV
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem integer_gram : ∀ i j : Idx, safeEntry i j = true :=
    exhaust (fun i => ∀ j, safeEntry i j = true)
      ⟨gram0, gram1, gram2, gram3, gram4, gram5, gram6, gram7, gram8, gram9, gram10, gram11, gram12, gram13, gram14, gram15, gram16, gram17, gram18, gram19, gram20, gram21, gram22, gram23, gram24, gram25, gram26, gram27, gram28, gram29, gram30, gram31, gram32, gram33, gram34, gram35, gram36, gram37, gram38, gram39, gram40, gram41, gram42, gram43, gram44, gram45, gram46, gram47, gram48, gram49, gram50, gram51, gram52, gram53, gram54, gram55, gram56, gram57, gram58, gram59, gram60, gram61, gram62, gram63⟩

theorem revised_strong (b k : ℝ) (nk : k ≠ 0) (p : params true b k) :
    ∀ v : Fin 64 → ℝ, (∑ i, v i^2) = 1 → 203950001/100000000000 ≤ output (fullA b k nk) v :=
  via_factor rows553_eq integer_gram b k nk p

theorem revised_floor (b k : ℝ) (nk : k ≠ 0) (p : params true b k)
    (v : Fin 64 → ℝ) (hv : (∑ i, v i^2) = 1) :
    20395/10000000 ≤ output (fullA b k nk) v :=
  le_trans (by norm_num) (revised_strong b k nk p v hv)

theorem half_margin (b k : ℝ) (nk : k ≠ 0) (par : params true b k)
    (H : Letter → MatR 6) (h : ∀ a, Gen (H a)) (δ : ℝ)
    (p : 0 ≤ δ) (small : δ ≤ 212/1000000)
    (diff : ∀ a x, ∑ y, |revisedG b k nk a x y - H a x y| ≤ δ)
    (v : Fin 64 → ℝ) (hv : (∑ i, v i ^ 2) = 1) :
    20395/20000000 ≤ output (fullB H) v := by
  have h1 := output_add (fullA b k nk - fullB H) (fullB H) v
  rw [sub_add_cancel] at h1
  have h2 := (output_le_operator (fullA b k nk - fullB H) v hv.le).trans (op_bound b k nk H h δ p diff)
  linarith only [revised_floor b k nk par v hv,h1,h2,small]

theorem calibrated_rank (b k : ℝ) (nk : k ≠ 0) (par : params true b k)
    (H : Letter → MatR 6) (h : ∀ a, Gen (H a)) (δ : ℝ)
    (p : 0 ≤ δ) (small : δ ≤ 424/1000000)
    (diff : ∀ a x, ∑ y, |revisedG b k nk a x y - H a x y| ≤ δ) :
    Module.finrank ℝ (LinearMap.range (endpointMatrix H).mulVecLin) = 64 :=
  perturbed_rank b k nk (revised_floor b k nk par) H h δ p small diff

theorem calibrated_floor (b k : ℝ) (nk : k ≠ 0) (par : params true b k)
    (H : Letter → MatR 6) (h : ∀ a, Gen (H a)) (δ : ℝ)
    (p : 0 ≤ δ) (small : δ ≤ 424/1000000)
    (diff : ∀ a x, ∑ y, |revisedG b k nk a x y - H a x y| ≤ δ)
    (v : Fin 64 → ℝ) (hv : (∑ i, v i ^ 2) = 1) :
    43/10000000 ≤ output (fullB H) v :=
  perturbed_floor b k nk (revised_floor b k nk par) H h δ p small diff v hv
end Kinetic.Uniform.Grid.Fast.VI
