import LayerSignature
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} {A : M n → Prop} {L : List (X n)} {i j : Fin n}
theorem atSwap (i : Fin n) (x : X n) : swap i x i = !x i := by
  unfold swap; split <;> simp [toggle] <;> rename_i h <;> simp [Ne.symm h]
theorem awaySwap {k : Fin n} (e : k ≠ i) (f : k ≠ rev i) (x : X n) :
    swap i x k = x k := by unfold swap; split <;> simp [toggle,e,f]
theorem involSwap (i : Fin n) (x : X n) : swap i (swap i x) = x := by
  unfold swap
  split
  · simp
  · rw [toggComm (rev i) i (toggle (rev i) x)]; simp
theorem togSwap (i k : Fin n) (x : X n) :
    toggle k (swap i x) = swap i (toggle k x) := by
  unfold swap
  split
  · exact toggComm _ _ _
  · rw [toggComm k i,toggComm k (rev i)]
theorem refTog (k : Fin n) (x : X n) :
    reflect (toggle k x) = toggle (rev k) (reflect x) := by
  funext j
  have e : rev j = k ↔ j = rev k := ⟨fun h => by rw [← h,rev_rev], by rintro rfl; simp⟩
  simp [reflect,toggle,e]
theorem refSwap (i : Fin n) (x : X n) :
    reflect (swap i x) = swap i (reflect x) := by
  unfold swap
  split
  · rename_i h
    rw [refTog,h]
  · rw [refTog,refTog,rev_rev,toggComm]
namespace Ops
variable (h : Ops A L)
include h
theorem conj (k : Fin n) {B : M n} (g : A (G k)) (b : A B) :
    A (fun x y => B (swap k x) (swap k y)) := by
  refine Eq.mpr (congrArg A ?_) (h.mul g (h.mul b g))
  funext x y
  unfold product
  rw [sum_one _ h.l.1 (h.l.2 (swap k x)) (fun a _ ne => by simp [G,shift,realOps,ne])]
  rw [sum_one _ h.l.1 (h.l.2 (swap k y)) (fun a _ ne => by
    have e : y ≠ swap k a := fun e => ne (by rw [e,involSwap])
    simp [G,shift,realOps,e])]
  simp [G,shift,realOps,involSwap]

theorem conjWay {u v : F n} {b : Bool} (k : Fin n) (e : i ≠ k) (d : i ≠ rev k)
    (g : A (G k)) (q : A (Way i (rev i) b u v)) :
    A (Way i (rev i) b (fun x => u (swap k x)) (fun x => v (swap k x))) := by
  refine Eq.mpr (congrArg A ?_) (h.conj k g q)
  funext x y
  have eq (a : Fin n) : swap k y = toggle a (swap k x) ↔ y = toggle a x := by
    rw [togSwap]
    exact ⟨fun h => by simpa only [involSwap] using congrArg (swap k) h,congrArg _⟩
  have er : rev i ≠ k := fun z => d (by simpa using congrArg rev z)
  have dr : rev i ≠ rev k := mt rev_inj e
  simp [Way,Block,tf,shift,eq,awaySwap e d,awaySwap er dr]
end Ops
end Kinetic.Layer
