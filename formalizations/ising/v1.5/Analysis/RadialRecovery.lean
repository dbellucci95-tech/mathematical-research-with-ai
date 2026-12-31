import RadialStep
import SpectralConstant
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {A : M n → Prop} {L : List (X n)} {a b : ℝ}
namespace Ops
variable (h : Ops A L)
include h
theorem recoverArms (hn : 6 ≤ n) (raw : A (rawAll n)) (m : A (D fun x => (sensor x : ℝ)))
    (z : A (D fun x => s (x 0))) (p : A (D (spins 1))) (hb : b ≠ 0) (d : A (D (quadratic a b)))
    (j : Fin n) (hj : Arm j) : A (D (spins j)) := by
  generalize ej : j.val = t
  induction t using Nat.strong_induction_on generalizing j with
  | h t ih =>
    obtain ⟨pos,lim⟩ := hj
    by_cases v : j.val=1
    · have eq : j = 1 := Fin.ext (by rw [v]; exact (Nat.mod_eq_of_lt (show 1<n by omega)).symm)
      rw [eq]; exact p
    have old (k : Fin n) (u : k.val < j.val) (ak : Arm k) := ih k.val (by omega) k ak rfl
    have active (k : Fin n) (u : k.val < j.val) := h.innerCan raw z (i:=k) (by omega) (old k u)
    let i : Fin n := ⟨j.val-2,by omega⟩
    have ij : i.val+2=j.val := by dsimp [i];omega
    have di : Disjoint (layer i) (inside n j.val)ᶜ := by
      apply Finset.disjoint_left.mpr
      intro k a e
      have l := (radEq (j:=i) (by omega)).mp a
      simp [inside,l] at e
      omega
    have obs := extractCut h (active i (by omega)) ((interiorCan _ lim.le active).opposite h raw) di d
    by_cases e : i.val=0
    · rw [show i = 0 from Fin.ext e] at obs
      apply classFunction laws h.l h.c h.one
      intro x y g
      have eq := g _ obs
      have st : s (x 0) = s (y 0) := g _ z
      have ne : s (y 0) ≠ 0 := by cases y 0 <;> norm_num [s]
      have c := outer_center hn (j:=j) ⟨pos,lim⟩ (by omega)
      simp only [(c x).1,(c x).2,(c y).1,(c y).2,st,mul_zero,zero_add] at eq
      exact mul_left_cancel₀ ne (mul_left_cancel₀ hb eq)
    have ai : Arm i := ⟨by omega,by omega⟩
    apply h.nextDistant raw m ai ⟨pos,lim⟩ (by omega) (old i (by omega) ai)
    apply classFunction laws h.l h.c h.one
    intro x y g
    have eq := g _ obs
    have c := outer_edge hn ai ⟨pos,lim⟩ ij
    simp only [(c x).1,(c x).2,(c y).1,(c y).2,mul_zero,zero_add] at eq
    exact mul_left_cancel₀ hb eq
theorem recoverEdges (hn : 6 ≤ n) (raw : A (rawAll n)) (z : A (D fun x => s (x 0)))
    (ha : a ≠ 0) (hab : a-b ≠ 0) (d : A (D (quadratic a b)))
    (p : ∀ i, Arm i → A (D (spins i))) (i j : Fin n) (ai : Arm i) (aj : Arm j) (ij : i.val+1=j.val) :
    A (D (edge i j)) := by
  have obs := extractCut h (h.innerCan raw z ai.2 (p i)) (h.innerCan raw z aj.2 (p j))
    (separated ai aj (by omega)) d
  apply classFunction laws h.l h.c h.one
  intro x y g
  have eq := g _ obs
  have c := adjacent hn ai aj ij
  have ui : spins i x = spins i y := g _ (p i ai)
  have uj : spins j x = spins j y := g _ (p j aj)
  simp only [(c x).1,(c x).2,(c y).1,(c y).2,ui,uj] at eq
  by_cases f : 2*j.val+1=n
  · rw [if_pos f,if_pos f] at eq
    apply mul_left_cancel₀ hab
    linear_combination eq
  simp only [if_neg f,mul_zero,add_zero] at eq
  exact mul_left_cancel₀ ha eq
end Ops
theorem constant : Target true := by
  intro n inst hn r hc A L h q m _ z p
  have e : Constant r := hc.mpr rfl
  obtain ⟨B,h',raw,dd,di⟩ := conjugation hn e h q m
  obtain ⟨a,b,ha,hb,hab,d⟩ := escape_even r e h' raw dd
  have z' := (di _).mp z
  have arms := h'.recoverArms hn raw ((di _).mp m) z' ((di _).mp p) hb d
  have edges := h'.recoverEdges hn raw z' ha hab d arms
  exact h.finish m z (fun i ai => (di _).mpr (arms i ai))
    (fun i j ai aj ij => (di _).mpr (edges i j ai aj ij))
theorem constant_case : Case Constant := by
  intro n inst hn r e
  exact toCase _ constant n hn r (iff_of_true e rfl)
end Kinetic.Layer
