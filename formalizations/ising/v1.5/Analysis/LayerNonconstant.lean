import LayerStep
import ClockSpec
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {A : M n → Prop} {L : List (X n)} {i j : Fin n}

theorem arm1 (hn : 6 ≤ n) : Arm (1 : Fin n) := by
  have t : (1:Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  simp only [Arm,t]; omega

omit [NeZero n] in
theorem asSpins (i : Fin n) : (fun x : X n => laws.value (plus x i)) = spins i := by
  funext x
  change (plus x i : ℝ) = _
  simp [plus,spins,spin]
omit [NeZero n] in
theorem asEdge (i j : Fin n) : (fun x : X n => laws.value (corr x i j)) = edge i j := by
  funext x
  change (corr x i j : ℝ) = _
  simp [corr,edge,spin]

namespace Ops
variable (h : Ops A L)
include h
theorem march (hn : 6 ≤ n) (r : Rates) (e : ¬ Constant r)
    (m : A (D fun x => (sensor x : ℝ))) (q : A (∑ k,tf k (rateVec r k)))
    (f : A (G 0)) (p : A (D (spins 1))) :
    ∀ i, Arm i → A (part r i) ∧ A (G (i-1)) := by
  intro i
  induction i using WellFounded.induction (measure (fun i : Fin n => i.val)).wf with
  | h i ih =>
    intro a
    have pr := a.1
    have b : (i-1).val + 1 = i.val := by
      rw [Fin.val_sub_one_of_ne_zero (show i ≠ 0 by intro z; rw [z] at pr; exact Nat.lt_irrefl _ pr)]
      omega
    by_cases c : i.val = 1
    · have eq : i = 1 := Fin.ext (c.trans (Nat.mod_eq_of_lt (by omega : 1 < n)).symm)
      rw [eq,sub_self]
      exact ⟨h.firstPart r (arm1 hn) p q,f⟩
    have ap : Arm (i-1) := by unfold Arm at *; omega
    obtain ⟨pi,gi⟩ := ih (i-1) (show (i-1).val < i.val by omega) ap
    have frame : Frame (i-1) i := ⟨ap,⟨a.1,a.2.le⟩,b⟩
    obtain ⟨_,_,u,v⟩ := h.runStep frame a r e m q pi gi
    exact ⟨v,u⟩

theorem finish (m : A (D fun x => (sensor x : ℝ))) (z : A (D fun x => s (x 0)))
    (d : ∀ i, Arm i → A (D (spins i)))
    (edges : ∀ i j, Arm i → Arm j → i.val + 1 = j.val → A (D (edge i j))) :
    Further realOps laws.toCoordinates A 0 1 := by
  constructor
  · intro k fk nk
    change A (D fun x => (Ising.sign (x k) : ℝ))
    simp only [spin]
    exact h.far m z d k fk nk
  · intro i ai _
    rw [asSpins]
    exact d _ ai
  · intro i j ai aj ij
    rw [asEdge]
    exact edges i j ai aj ij
end Ops

theorem nonconstant : Target false := by
  intro n inst hn r hc A L h q m f z p
  have e : ¬ Constant r := fun t => Bool.false_ne_true (hc.mp t)
  have off := h.allEdges r m q
  have path := h.march hn r e m off f p
  have claim (i j : Fin n) (k : Frame i j) :=
    h.fromRates k r e (h.extractRates k r m (path i k.a).1 (path i k.a).2)
  have interior (i : Fin n) (a : Arm i) (b : 2*(i.val+1) ≤ n) : A (D (spins i)) := by
    let j : Fin n := ⟨i.val + 1,by omega⟩
    exact (claim i j ⟨a,⟨by dsimp [j];omega,b⟩,rfl⟩).1
  apply h.finish m z
  · intro i ai
    by_cases b : 2*(i.val+1) ≤ n
    · exact interior i ai b
    apply h.residual i m
    intro k nei ner
    have it := ai.2
    rcases rev_classify k with fk|a|a
    · rcases fixedSite k fk with rfl|e
      · refine Eq.mpr (congrArg A ?_) (h.add z z)
        funext x y
        simp [spins,fk,D,diagonal,realOps]; split <;> simp
      omega
    · exact interior k a (by unfold Arm at a; omega)
    · have eq : spins k = spins (rev k) := by funext x; simp [spins,add_comm]
      rw [eq]
      have ne : rev k ≠ i := fun e => ner (by simpa using congrArg rev e)
      exact interior _ a (by unfold Arm at a; omega)
  · intro i j ai aj ij
    exact (claim i j ⟨ai,⟨aj.1,aj.2.le⟩,ij⟩).2.1

theorem toCase (b : Bool) (hc : Target b) : Case (fun r => Constant r ↔ b = true) := by
  intro n inst hn r e ε τ he ne ht L l q f z p
  have c : Ops (menu L r ε τ) L := ⟨l,generatedClosed,fun _ _ o _ _ _ => o⟩
  have m : menu L r ε τ (D fun x => (sensor x : ℝ)) := by
    apply (sensorGoal n ℝ realOps laws L l sensor _ _ _).mp
    exact fun _ _ _ _ _ d => d
  have g : menu L r ε τ (G 0) := by
    refine Eq.mpr (congrArg (menu L r ε τ) ?_) f
    funext x y
    simp [G,swap,rev,shift,flipMatrix,realOps]
  change menu L r ε τ (D fun x => (Ising.sign (x 0) : ℝ)) at z
  simp only [spin] at z
  rw [asSpins] at p
  exact hc n hn r e _ L c q m g z p

theorem nonconstant_case : Case (fun r => ¬ Constant r) := by
  intro n inst hn r e
  exact toCase _ nonconstant n hn r (iff_of_false e Bool.false_ne_true)

end Kinetic.Layer
