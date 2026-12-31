import LayerExtract
import LayerResidual
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {A : M n → Prop} {L : List (X n)} {i j : Fin n}

theorem gateLocal (k : Frame i j) (r : Rates) (b : Bool) (x : X n) :
    gate b (x i) * rateVec r i x = dir i j b (rate r b false) x := by
  simp only [dir,rateVec,localRate,k.next,rate]
  cases b <;> cases x i <;> simp [gate]

theorem gateLocalRef (k : Frame i j) (r : Rates) (b : Bool) (x : X n) :
    gate b (x (rev i)) * rateVec r (rev i) x = dir i j b (rate r b false) (reflect x) := by
  rw [← gateLocal k]
  have z := local_symm r (reflect x) i
  rw [refl_refl] at z
  exact congrArg (fun u => gate b (x (rev i)) * u) z

theorem flipPrev (k : Frame i j) (b : Bool) (r : Rates) (x : X n) :
    rate r b false (swap (i-1) x (i-1), swap (i-1) x j) = rate r b true (x (i-1),x j) := by
  rw [atSwap,awaySwap k.away k.away']
  rfl

namespace Ops
variable (h : Ops A L)
include h
theorem extractRates (k : Frame i j) (r : Rates)
    (m : A (D fun x => (sensor x : ℝ))) (q : A (part r i))
    (g : A (G (i-1))) (b c : Bool) : A (directed i j b (rate r b c)) := by
  have t : A (directed i j b (rate r b false)) := by
    have d := h.splitDir m q b
    simpa only [Way,Block,gateLocal k,gateLocalRef k,directed] using d
  cases c
  · exact t
  · have ne : i ≠ rev (i-1) := fun e => k.before' (by simpa using congrArg rev e.symm)
    have z := h.conjWay (i:=i) (b:=b) (u := fun x => rate r b false (x (i-1),x j))
      (v := fun x => rate r b false (reflect x (i-1),reflect x j))
      (i-1) (Ne.symm k.before) ne g t
    simp only [flipPrev k,refSwap] at z
    exact z

theorem runStep (k : Frame i j) (hj : Arm j) (r : Rates) (e : ¬ Constant r)
    (m : A (D fun x => (sensor x : ℝ))) (q : A (∑ k,tf k (rateVec r k)))
    (p : A (part r i)) (g : A (G (i-1))) :
    A (D (spins i)) ∧ A (D (edge i j)) ∧ A (G i) ∧ A (part r j) := by
  obtain ⟨a,b,c⟩ := h.fromRates k r e (h.extractRates k r m p g)
  exact ⟨a,b,c,h.nextPart r k hj b q p⟩
end Ops
end Kinetic.Layer
