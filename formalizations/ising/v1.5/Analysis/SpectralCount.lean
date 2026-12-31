import Spectral
noncomputable section
namespace Kinetic
open Ising
open scoped Classical
variable {n : ℕ}

def halfSite (_hn : 6 ≤ n) (i : Fin n) : Fin (n/2 + 1) :=
  ⟨min i.val (rev i).val,by simp only [rev]; split <;> omega⟩
def siteIn (hn : 6 ≤ n) (i : Fin (n/2 + 1)) : Fin n := ⟨i.val,by omega⟩

def fixedEquiv (hn : 6 ≤ n) : {x : X n // reflect x = x} ≃ (Fin (n/2+1) → Bool) where
  toFun x i := x.val (siteIn hn i)
  invFun v := ⟨fun i => v (halfSite hn i),by
    funext i
    change v (halfSite hn (rev i)) = v (halfSite hn i)
    simp [halfSite, min_comm]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change x.val (siteIn hn (halfSite hn i)) = x.val i
    by_cases h : i.val ≤ (rev i).val
    · have eq : siteIn hn (halfSite hn i) = i := Fin.ext (min_eq_left h)
      rw [eq]
    · have eq : siteIn hn (halfSite hn i) = rev i := Fin.ext (min_eq_right (not_le.mp h).le)
      rw [eq]
      exact congrFun x.property i
  right_inv v := by
    funext i
    change v (halfSite hn (siteIn hn i)) = v i
    apply congrArg v
    apply Fin.ext
    simp only [halfSite,siteIn,rev]
    split <;> omega

theorem fixed_count (hn : 6 ≤ n) :
    Fintype.card {x : X n // reflect x = x} = 2^(n/2+1) := by
  rw [Fintype.card_congr (fixedEquiv hn)]
  simp [Fintype.card_fun]

def key (x : X n) := (Fintype.equivFin (X n) x).val

theorem key_inj : Function.Injective (key (n:=n)) := by
  intro x y h
  exact (Fintype.equivFin (X n)).injective (Fin.ext h)

def validRep (x : X n) := key x ≤ key (reflect x)
abbrev Reps (n : ℕ) := {x : X n // validRep x}
def reflection (n : ℕ) : Equiv.Perm (X n) := ⟨reflect,reflect,refl_refl,refl_refl⟩

theorem count_rep (hn : 6 ≤ n) :
    Fintype.card (Reps n) = (2^n + 2^(n/2+1))/2 := by
  let I := fun x : X n => if validRep x then 1 else (0 : ℕ)
  let J := fun x : X n => if reflect x = x then 1 else (0 : ℕ)
  have ih (x : X n) : I x + I (reflect x) = 1 + J x := by
    rcases lt_trichotomy (key x) (key (reflect x)) with lt | eq | gt
    · have ne : reflect x ≠ x := fun e => lt.ne (congrArg key e.symm)
      simp [I,J,validRep,ne,lt.le,lt]
    · have e := key_inj eq
      simp only [I,J,validRep, refl_refl,eq,if_pos (le_refl _),if_pos e.symm]
    · have ne : reflect x ≠ x := fun e => gt.ne (congrArg key e)
      simp [I,J,validRep,ne,gt.le,gt]
  have sumI : ∑ x, I x = Fintype.card (Reps n) := by
    simp [I,Reps,Fintype.card_subtype]
  have sumJ : ∑ x, J x = 2^(n/2+1) := by
    rw [←fixed_count hn]
    simp [J,Fintype.card_subtype]
  have sumR : ∑ x, I (reflect x) = ∑ x, I x := Equiv.sum_comp (reflection n) I
  have sum : ∑ x, (I x + I (reflect x)) = ∑ x, (1 + J x) := Finset.sum_congr rfl (fun x _ => ih x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sumR,sumI,sumJ] at sum
  simp [X,Fintype.card_fun] at sum
  omega

def rep (x : X n) : Reps n :=
  if h : validRep x then ⟨x,h⟩ else ⟨reflect x, by
    unfold validRep at *
    rw [refl_refl]
    exact (not_le.mp h).le⟩

theorem rep_invariant (x : X n) : rep (reflect x) = rep x := by
  apply Subtype.ext
  unfold rep validRep
  split_ifs with a b c
  · rw [refl_refl] at a
    exact key_inj (le_antisymm a b)
  · rfl
  · exact refl_refl x
  · rw [refl_refl] at a
    exact False.elim (a (not_le.mp c).le)

def evenSpace (n : ℕ) : Submodule ℝ (X n → ℝ) where
  carrier := {f | Ising.Symmetric f}
  zero_mem' := fun _ => rfl
  add_mem' := fun {_f _g} a b x => congrArg₂ (· + ·) (a x) (b x)
  smul_mem' := fun a _f b x => congrArg (a * ·) (b x)

def evalRep (n : ℕ) : evenSpace n ≃ₗ[ℝ] (Reps n → ℝ) where
  toFun f x := f.val x.val
  invFun v := ⟨fun x => v (rep x), fun x => congrArg v (rep_invariant x)⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change f.val (rep x).val = f.val x
    unfold rep
    split
    · rfl
    · exact f.property x
  right_inv v := by
    funext x
    exact congrArg v (show rep x.val = x by simp [rep,x.property])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem even_dimension (hn : 6 ≤ n) :
    Module.finrank ℝ (evenSpace n) = (2^n + 2^(n/2+1))/2 := by
  rw [LinearEquiv.finrank_eq (evalRep n),Module.finrank_pi,count_rep hn]
end Kinetic
