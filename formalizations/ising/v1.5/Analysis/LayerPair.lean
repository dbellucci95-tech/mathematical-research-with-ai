import LayerOps
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} {A : M n → Prop} {L : List (X n)}
  {f g : F n} {B C : M n} {i j : Fin n}

def Block (i j : Fin n) (u v : F n) := tf i u + tf j v
def Way (i j : Fin n) (b : Bool) (u v : F n) :=
  Block i j (fun x => gate b (x i)*u x) (fun x => gate b (x j)*v x)
def Stable (i j : Fin n) (u : F n) := (∀ x, u (toggle i x) = u x) ∧ (∀ x, u (toggle j x) = u x)
theorem gateSplit (b v : Bool) : gate b v = 1/2 + s b / 4 * (2 * s v) := by
  cases b <;> cases v <;> norm_num [gate,s]
theorem spin : ∀ b : Bool, (Ising.sign b : ℝ) = s b := by
  intro b; cases b <;> simp [Ising.sign,s]
theorem smulShift (i : Fin n) (f : F n) (x y : X n) :
    ((sensor x : ℝ) - (sensor y : ℝ)) * tf i f x y = 2*s (x i)*tf i f x y := by
  by_cases e : y = toggle i x
  · rw [e,changeSum]
    push_cast
    rw [spin]; ring
  simp [tf,shift,e]

namespace Ops
variable (h : Ops A L)
include h
theorem splitDir {u v : F n} (m : A (D fun x => (sensor x : ℝ))) (q : A (Block i j u v)) (b : Bool) :
    A (Way i j b u v) := by
  refine Eq.mpr (congrArg A ?_) (h.add (h.scale (1/2) q) (h.scale (s b /4) (h.ad m q)))
  funext x y
  simp only [Way,Block,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,smulShift]
  simp only [tf,shift,gateSplit]
  split <;> split <;> ring
theorem fourProd (i j : Fin n) (u v w z : F n) :
    product realOps L (Block i j u v) (Block i j w z) =
    D (fun x => u x*w (toggle i x) + v x*z (toggle j x)) +
    shift (fun x => toggle i (toggle j x))
      (fun x => u x*z (toggle i x) + v x*w (toggle j x)) := by
  have addL (a b c : M n) : product realOps L (a+b) c = product realOps L a c + product realOps L b c := by
    funext x y
    simp only [product,Pi.add_apply,realOps,add_mul]
    exact sumAdd laws L (fun k => a x k*c k y) (fun k => b x k*c k y)
  have addR (a b c : M n) : product realOps L a (b+c) = product realOps L a b + product realOps L a c := by
    funext x y
    simp only [product,Pi.add_apply,realOps,mul_add]
    exact sumAdd laws L (fun k => a x k*b k y) (fun k => a x k*c k y)
  unfold Block tf
  rw [addL,addR,addR,h.twoProd,h.twoProd,h.twoProd,h.twoProd]
  funext x y
  simp only [Pi.add_apply,shift,toggleTwice,toggComm j i,D,diagonal,realOps]
  by_cases a : x = y
  · simp only [if_pos a,if_pos a.symm]; split <;> ring
  · simp only [if_neg a,if_neg (Ne.symm a)]; split <;> ring

theorem rawG (ne : i ≠ rev i) (q : A (tf i (fun _ => 1) + tf (rev i) (fun _ => 1))) :
    A (G i) := by
  change A (Block i (rev i) (fun _ => 1) (fun _ => 1)) at q
  have z := h.mul q q
  rw [h.fourProd] at z
  refine Eq.mpr (congrArg A ?_) (h.sub (h.scale (1/2) z) h.one)
  funext x y
  simp only [G,swap,Ne.symm ne,↓reduceIte,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,D,diagonal,shift,realOps]
  split <;> split <;> ring
theorem commGate (ne : i ≠ j) {u v w z : F n} (a : Stable i j u) (b : Stable i j v)
    (c : Stable i j w) (d : Stable i j z) (p : A (Way i j true u v)) (m : A (Way i j false w z)) :
    A (D (fun x => s (x i)*(u x*w x) + s (x j)*(v x*z x))) := by
  have t := h.bracket p m
  unfold Way at t
  rw [h.fourProd,h.fourProd] at t
  refine Eq.mpr (congrArg A ?_) t
  funext x y
  simp only [Pi.add_apply,Pi.sub_apply,D,diagonal,realOps,shift,a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,toggleAt]
  rw [show toggle i x j = x j by simp [toggle,Ne.symm ne],
      show toggle j x i = x i by simp [toggle,ne]]
  cases x i <;> cases x j <;> simp only [gate,s, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> split <;> split <;> ring
theorem raw (ne : i ≠ rev i) (m : A (D fun x => (sensor x : ℝ)))
    (q : A (tf i (fun _ => 1) + tf (rev i) (fun _ => 1))) : A (D (spins i)) := by
  have a : Stable i (rev i) (fun _ => (1:ℝ)) := ⟨fun _ => rfl,fun _ => rfl⟩
  have t := h.commGate ne a a a a (h.splitDir m q true) (h.splitDir m q false)
  simpa only [one_mul,mul_one,spins] using t
end Ops
end Kinetic.Layer
