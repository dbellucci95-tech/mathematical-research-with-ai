import Radial
import LayerNonconstant
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {A : M n → Prop} {L : List (X n)} {i j : Fin n}
theorem distantSq (hi : Arm i) (hj : Arm j) (lt : i.val < j.val) (k : Fin n) (x : X n) :
    (edge i j x - edge i j (toggle k x))^2 =
    if k ∈ (layer i ∪ layer j) then 4 else 0 := by
  unfold layer
  have a := hi.notFixed
  have b := hj.notFixed
  have c : i ≠ j := by omega
  have d : i ≠ rev j := by
    have := hj.2
    rw [Ne,Fin.ext_iff]
    simp only [rev,if_neg (Nat.ne_of_gt hj.1)]
    omega
  have e : j ≠ rev i := fun t => d (by simpa using congrArg rev t.symm)
  have f : rev i ≠ rev j := mt rev_inj c
  by_cases hi : k=i
  · rw [hi]; simp [edge,toggle,Ne.symm c,Ne.symm a,Ne.symm d]
    cases x i <;> cases x j <;> norm_num [s]
  by_cases hr : k=rev i
  · rw [hr]; simp [edge,toggle,a,e,Ne.symm f]
    cases x (rev i) <;> cases x (rev j) <;> norm_num [s]
  by_cases hj : k=j
  · rw [hj]; simp [edge,toggle,c,Ne.symm e,Ne.symm b]
    cases x i <;> cases x j <;> norm_num [s]
  by_cases hu : k=rev j
  · rw [hu]; simp [edge,toggle,d,b,f]
    cases x (rev i) <;> cases x (rev j) <;> norm_num [s]
  simp [edge,toggle,hi,hr,hj,hu,Ne.symm hi,Ne.symm hr,Ne.symm hj,Ne.symm hu]
theorem separated (hi : Arm i) (hj : Arm j) (lt : i.val < j.val) : Disjoint (layer i) (layer j) := by
  apply Finset.disjoint_left.mpr
  intro k a b
  exact lt.ne (((radEq hi.2).mp a).symm.trans ((radEq hj.2).mp b))
namespace Ops
variable (h : Ops A L)
include h
theorem innerCan (raw : A (rawAll n)) (z : A (D fun x => s (x 0))) (u : 2*i.val < n)
    (a : Arm i → A (D (spins i))) : Can A (layer i) := by
  apply canLayer h
  by_cases e : i.val = 0
  · have eq : i = 0 := Fin.ext e
    subst i
    have b := h.extractRaw z {0} (fun _ _ => 1) raw (by
      intro k x
      by_cases t : k = 0
      · subst k; cases hx : x 0 <;> norm_num [toggle,s,hx]
      simp [toggle,t,Ne.symm t])
    simpa [G,swap,rev,tf] using b
  have hi : Arm i := ⟨by omega,u⟩
  apply h.rawG hi.notFixed
  simpa only [Finset.sum_pair hi.notFixed] using h.extractRaw (a hi) _ (fun _ _ => 1) raw (spinsSq hi)
theorem nextDistant (raw : A (rawAll n)) (m : A (D fun x => (sensor x : ℝ)))
    (hi : Arm i) (hj : Arm j) (lt : i.val < j.val) (s₀ : A (D (spins i))) (e : A (D (edge i j))) :
    A (D (spins j)) := by
  have u := h.extractRaw e _ (fun _ _ => 1) raw (distantSq hi hj lt)
  have w := h.extractRaw s₀ (layer i) (fun _ _ => 1) raw (spinsSq hi)
  rw [Finset.sum_union (separated hi hj lt)] at u
  have p := h.sub u w
  rw [add_sub_cancel_left,layer,Finset.sum_pair hj.notFixed] at p
  exact h.raw hj.notFixed m p
