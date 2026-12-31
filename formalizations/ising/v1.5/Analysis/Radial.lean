import Polar
import LayerExtract
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {A : M n → Prop} {L : List (X n)} {i j : Fin n}
theorem extractCut (h : Ops A L) {P U : Sites n} (p : Can A P) (u : Can A U)
    (dis : Disjoint P U) {a b : ℝ} (d : A (D (quadratic a b))) :
    A (D fun x => a*cut P U 1 x + b*cut P U (1+1) x) := by
  refine Eq.mpr (congrArg A ?_) (h.scale (1/4) (h.sub (h.sub d (p _ d)) (h.sub (u _ d) (u _ (p _ d)))))
  funext x y
  by_cases e : x=y
  · subst y
    simp only [D,diagonal,realOps,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,↓reduceIte,quadratic]
    linear_combination -a/4 * mixed P U dis 1 x - b/4 * mixed P U dis (1+1) x
  simp [D,diagonal,realOps,e]
def radius (i : Fin n) : ℕ := min i.val (n-i.val)
def inside (n t : ℕ) := Finset.univ.filter (fun i : Fin n => radius i < t)
@[simp] theorem radius_rev (i : Fin n) : radius (rev i) = radius i := by
  unfold radius rev
  split <;> simp only <;> omega
theorem radEq (hj : 2*j.val < n) : i ∈ layer j ↔ radius i = j.val := by
  simp only [layer,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,radius,rev]
  split <;> omega
theorem interiorCan (t : ℕ) (ht : 2*t ≤ n)
    (p : ∀ i : Fin n, i.val < t → Can A (layer i)) : Can A (inside n t) := by
  induction t with
  | zero =>
    intro f q
    have e (x : X n) : invert (inside n 0) x = x := by funext i; simp [invert,inside]
    simpa only [e] using q
  | succ t ih =>
    let k : Fin n := ⟨t,by omega⟩
    have le : 2*k.val < n := by dsimp [k];omega
    have eq : inside n (t+1) = inside n t ∪ layer k := by
      ext i
      simp only [inside,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,radEq le]
      change _ ↔ _ ∨ radius i = t
      omega
    rw [eq]
    apply (ih (by omega) (fun i l => p i (by omega))).join (p k (by dsimp [k];omega))
    apply Finset.disjoint_left.mpr
    intro i hi gi
    simp [inside,(radEq le).mp gi,k] at hi
theorem rad_plus (hn : 6 ≤ n) (hi : i.val+1<n) : (i+1).val = i.val+1 := by
  rw [Fin.val_add,show ((1:Fin n):ℕ) = 1 from Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt hi]
theorem rad_minus (hn : 6 ≤ n) (i : Fin n) :
    (i-1).val = if i.val = 0 then n-1 else i.val-1 := by
  by_cases e : i.val = 0
  · rw [if_pos e,show i = 0 from Fin.ext e,zero_sub,←rev_neg]
    simp only [rev,show ((1:Fin n):ℕ) = 1 from Nat.mod_eq_of_lt (show 1 < n by omega),one_ne_zero,↓reduceIte]
  rw [if_neg e,Fin.val_sub_one_of_ne_zero (show i ≠ 0 from fun eq => e (by rw [eq];rfl))]
theorem cut_pair (hi : Arm i) (U : Sites n) (d : Fin n) (x : X n) :
    cut (layer i) U d x = s (x i)*(side U x (i+d)+side U x (i-d)) +
    s (x (rev i))*(side U x (rev (i-d))+side U x (rev (i+d))) := by
  have e : rev i + d = rev (i-d) := by rw [rev_neg,rev_neg]; abel
  have f : rev i - d = rev (i+d) := by rw [rev_neg,rev_neg]; abel
  rw [cut,layer,Finset.sum_pair hi.notFixed,e,f]
theorem behind (hn : 6 ≤ n) (hi : Arm i) :
    radius (i-1) < i.val ∧ radius (i-(1+1)) ≤ i.val := by
  obtain ⟨p,q⟩ := hi
  unfold radius
  rw [←sub_sub,rad_minus hn (i-1),rad_minus hn i]
  split_ifs <;> omega
theorem outer_edge (hn : 6 ≤ n) (hi : Arm i) (hj : Arm j) (ij : i.val+2=j.val)
    (x : X n) :
    cut (layer i) (inside n j.val)ᶜ 1 x = 0 ∧
    cut (layer i) (inside n j.val)ᶜ (1+1) x = edge i j x := by
  have t := rad_plus hn (i:=i) (by omega)
  have f : i+(1+1) = j := by
    apply Fin.ext
    rw [←add_assoc,rad_plus hn (by omega),t,ij]
  have u : radius (i+1) < j.val := by unfold radius; omega
  have v := behind hn hi
  have w : radius j = j.val := min_eq_left (by have := hj.2;omega)
  simp only [cut_pair hi,side,Finset.mem_compl,inside,Finset.mem_filter,Finset.mem_univ,true_and,
    f,radius_rev,w,u,show radius (i-1)<j.val by omega,show radius (i-(1+1))<j.val by omega,
    lt_self_iff_false,not_true_eq_false,not_false_eq_true,↓reduceIte,edge]
  simp
theorem outer_center (hn : 6 ≤ n) (hj : Arm j) (ij : j.val=2) (x : X n) :
    cut (layer 0) (inside n j.val)ᶜ 1 x = 0 ∧
    cut (layer 0) (inside n j.val)ᶜ (1+1) x = s (x 0)*spins j x := by
  have o : (1:Fin n).val = 1 := Nat.mod_eq_of_lt (show 1 < n by omega)
  have e : 1+1 = j := Fin.ext (by rw [rad_plus hn (by omega),o,ij])
  have u : radius (1:Fin n) < j.val := by unfold radius;omega
  have w : radius j = j.val := min_eq_left (by have := hj.2;omega)
  simp [cut,layer,show rev (0:Fin n)=0 by rw [rev_neg,neg_zero],e,side,inside,←rev_neg,not_le.mpr u,w,spins]
theorem adjacent (hn : 6 ≤ n) (hi : Arm i) (hj : Arm j) (ij : i.val+1=j.val) (x : X n) :
    cut (layer i) (layer j) 1 x = edge i j x ∧
    cut (layer i) (layer j) (1+1) x = if 2*j.val+1=n then spins i x*spins j x-edge i j x else 0 := by
  have f : Frame i j := ⟨hi,⟨hj.1,hj.2.le⟩,ij⟩
  have g : i+(1+1) = j+1 := by rw [←add_assoc,f.next]
  have v := behind hn hi
  have u := hj.2
  have t := rad_plus hn (i:=j) (by omega)
  have w : radius j = j.val := min_eq_left (by omega)
  simp only [cut_pair hi,side,radEq u,g,f.next,radius_rev,w,show radius (i-1) ≠ j.val by omega,
    show radius (i-(1+1)) ≠ j.val by omega,↓reduceIte,edge,spins]
  by_cases a : 2*j.val+1=n
  · have eq : j+1 = rev j := by
      apply Fin.ext
      simp only [t,rev,if_neg (Nat.ne_of_gt hj.1)]
      omega
    simp [eq,w,a]
    ring
  have m : radius (j+1) ≠ j.val := by unfold radius;omega
  simp [a,m]
