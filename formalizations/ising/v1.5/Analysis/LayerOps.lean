import LayerSpec
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} {A : M n → Prop} {L : List (X n)}
  {f g : F n} {B C : M n}
namespace Ops
variable (h : Ops A L)
include h
theorem add (b : A B) (c : A C) : A (B+C) := h.c.2.1 _ _ b c
theorem mul (b : A B) (c : A C) : A (product realOps L B C) := h.c.2.2.2 _ _ b c
theorem scale (a : ℝ) (b : A B) : A (a • B) := h.c.2.2.1 a _ b
theorem sub (b : A B) (c : A C) : A (B-C) := by
  simpa [sub_eq_add_neg] using h.add b (h.scale (-1) c)
theorem bracket (b : A B) (c : A C) : A (product realOps L B C - product realOps L C B) :=
  h.sub (h.mul b c) (h.mul c b)
theorem ad (a : A (D f)) (b : A B) : A (fun x y => (f x - f y)*B x y) := by
  refine Eq.mpr (congrArg A ?_) (h.bracket a b)
  funext x y
  simp only [Pi.sub_apply,product]
  rw [sum_one _ h.l.1 (h.l.2 x) (fun k _ ne => by simp [D,diagonal,Ne.symm ne,realOps]),
      sum_one _ h.l.1 (h.l.2 y) (fun k _ ne => by simp [D,diagonal,ne,realOps])]
  simp [D,diagonal,realOps]; ring
theorem twice (a : A (D f)) (b : A B) : A (fun x y => ((f x-f y)^2 /4)*B x y) := by
  refine Eq.mpr (congrArg A ?_) (h.scale (1/4) (h.ad a (h.ad a b)))
  funext x y
  simp only [Pi.smul_apply,smul_eq_mul]
  ring
theorem twoProd (p q : X n → X n) (u v : F n) :
    product realOps L (shift p u) (shift q v) =
    shift (fun x => q (p x)) (fun x => u x * v (p x)) := by
  funext x y
  unfold product
  rw [sum_one _ h.l.1 (h.l.2 (p x)) (fun k _ ne => by simp [shift,ne,realOps])]
  simp [shift,realOps,mul_ite]
theorem extractRaw (a : A (D f)) (S : Finset (Fin n)) (v : Fin n → F n)
    (b : A (∑ i,tf i (v i)))
    (e : ∀ i x, (f x-f (toggle i x))^2 = if i ∈ S then 4 else 0) :
    A (∑ i ∈ S, tf i (v i)) := by
  refine Eq.mpr (congrArg A ?_) (h.twice a b)
  funext x y
  simp only [Finset.sum_apply,Finset.mul_sum]
  rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => i ∈ S)
      (f := fun i => (f x-f y)^2 /4 * tf i (v i) x y) (by
        intro i _ ne
        by_contra hp
        by_cases ey : y = toggle i x
        · simp [ey,e,hp] at ne
        · simp [tf,shift,ey] at ne)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases ey : y = toggle i x
  · rw [ey,e,if_pos hi]; ring
  · simp [tf,shift,ey]
end Ops
theorem toggComm (i j : Fin n) (x : X n) :
    toggle i (toggle j x) = toggle j (toggle i x) := by
  by_cases ij : i = j
  · rw [ij]
  funext k
  by_cases b : k=i
  · simp [b,toggle,ij]
  by_cases d : k=j
  · simp [d,toggle,Ne.symm ij]
  simp [toggle,b,d]
theorem togSelfNe (i : Fin n) (x : X n) : toggle i x ≠ x := by
  intro e; have := congrFun e i
  cases h : x i <;> simp [h] at this
theorem changes_iff (i : Fin n) (x y : X n) :
    changes x y i ↔ y = toggle i x := by
  constructor
  · rintro ⟨a,b⟩
    funext j
    by_cases h : j=i
    · rw [h,toggleAt]
      cases m : x i <;> cases n : y i <;> simp_all
    simp [toggle,h,b j h]
  · rintro rfl
    simp [changes,toggle]
    intro j h
    simp [h]
theorem changeSum (i : Fin n) (x : X n) :
    sensor (toggle i x) = sensor x - 2*Ising.sign (x i) := by
  unfold sensor
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase _ (fun j => Ising.sign (x j)) (Finset.mem_univ i)]
  have he : ∑ j ∈ Finset.univ.erase i, Ising.sign (toggle i x j) =
      ∑ j ∈ Finset.univ.erase i, Ising.sign (x j) := by
    exact Finset.sum_congr rfl fun j hj => by simp [toggle,(Finset.mem_erase.mp hj).1]
  rw [he,toggleAt]
  cases x i <;> simp [Ising.sign] <;> omega
