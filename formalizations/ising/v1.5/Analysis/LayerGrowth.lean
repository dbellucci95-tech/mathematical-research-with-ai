import LayerLevels
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} {L : List (X n)} {T U K : Mat n ℝ}
  {j : ℕ} {f : X n → ℝ} {b : Bool}

theorem Bounded.forget (h : Bounded L T U K b j f) : History realOps L sensor T U K b f := by
  induction h with
  | start => exact .start
  | more _ ih => exact ih
  | observe a _ ih => exact .observe a ih
  | base _ ih => exact .base ih
  | tag _ ih => exact .tag ih
  | insert _ ih => exact .insert ih

theorem Bounded.allow (h : Bounded L T U K b j f) : Bounded L T U K true j f := by
  induction h with
  | start => exact .start
  | more _ ih => exact .more ih
  | observe a _ ih => exact .observe a ih
  | base _ ih => exact .base ih
  | tag _ ih => exact .tag ih
  | insert p _ => exact .insert p

theorem space_like (h : f ∈ space L T U K b j) :
    Likelihood realOps L sensor T U K b f := by
  intro B l p
  let S : Submodule ℝ (X n → ℝ) :=
    { carrier := {u | B u},zero_mem' := l.1,add_mem' := l.2.1 _ _,smul_mem' := l.2.2 }
  have le : space L T U K b j ≤ S :=
    Submodule.span_le.mpr (fun _ z => p _ (Bounded.forget z))
  exact le h

theorem inc (L : List (X n)) (T U K : Mat n ℝ) (b : Bool) :
    Monotone (space L T U K b) := by
  apply monotone_nat_of_le_succ
  intro j
  exact Submodule.span_mono (fun _ h => Bounded.more h)
theorem allowSpace (L : List (X n)) (T U K : Mat n ℝ) (j : ℕ) :
    space L T U K false j ≤ space L T U K true j :=
  Submodule.span_mono (fun _ h => Bounded.allow h)

theorem liftAct {M : Mat n ℝ} {d : Bool} {i : ℕ}
    (h : ∀ g, Bounded L T U K b j g → Bounded L T U K d i (act realOps L M g))
    (p : f ∈ space L T U K b j) : act realOps L M f ∈ space L T U K d i := by
  let S := space L T U K d i
  have add (a b : Vec n ℝ) : act realOps L M (a+b) = act realOps L M a + act realOps L M b :=
    actAdd laws M a b
  have smul (v : ℝ) (a : Vec n ℝ) : act realOps L M (v • a) = v • act realOps L M a :=
    actScalar laws M v a
  refine Submodule.span_induction (p := fun g _ => act realOps L M g ∈ S)
    (fun g e => Submodule.subset_span (h g e)) ?_ ?_ ?_ p
  · have t := smul 0 0
    rw [zero_smul,zero_smul] at t
    change act realOps L M 0 ∈ S; rw [t]; exact S.zero_mem
  · intro a b _ _ ha hb; rw [add]; exact S.add_mem ha hb
  · intro v a _ ha; rw [smul]; exact S.smul_mem v ha

theorem plateau (eq : space L T U K b (j+1) ≤ space L T U K b j)
    (insert : b = true → ∀ g, History realOps L sensor T U K false g →
      act realOps L K g ∈ space L T U K b j)
    (p : Likelihood realOps L sensor T U K b f) : f ∈ space L T U K b j := by
  let S := space L T U K b j
  have l : linearSpace realOps (fun g => g ∈ S) :=
    ⟨S.zero_mem,fun _ _ => S.add_mem,fun a _ => S.smul_mem a⟩
  apply p _ l
  suffices ∀ d g, History realOps L sensor T U K d g → d = b → g ∈ S from
    fun _ e => this b _ e rfl
  intro d g hg
  induction hg with
  | start =>
    intro _
    exact inc L T U K b (Nat.zero_le j) (Submodule.subset_span Bounded.start)
  | observe a _ ih => exact fun e => liftAct (fun _ => Bounded.observe a) (ih e)
  | base _ ih => exact fun e => eq (liftAct (fun _ => Bounded.base) (ih e))
  | tag _ ih => exact fun e => eq (liftAct (fun _ => Bounded.tag) (ih e))
  | insert p _ => exact fun e => insert e.symm _ p

theorem saturate (V : ℕ → Submodule ℝ (X n → ℝ)) (W : Submodule ℝ (X n → ℝ))
    (m : Monotone V) (le : ∀ i, V i ≤ W)
    (stop : ∀ i, V (i+1) ≤ V i → W ≤ V i)
    (j : ℕ) (bound : Module.finrank ℝ W ≤ Module.finrank ℝ (V 0) + j) : V j = W := by
  by_cases e : ∃ i < j, V (i+1) ≤ V i
  · obtain ⟨i,u,v⟩ := e
    exact le_antisymm (le j) ((stop _ v).trans (m u.le))
  have g : ∀ i ≤ j, Module.finrank ℝ (V 0) + i ≤ Module.finrank ℝ (V i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro h
      have gt : V i < V (i+1) := lt_of_le_of_ne (m (Nat.le_succ i)) (fun s => e ⟨i,h,s.ge⟩)
      have := Submodule.finrank_lt_finrank_of_lt gt
      have := ih (by omega)
      omega
  exact Submodule.eq_of_le_of_finrank_le (le j) (bound.trans (g j le_rfl))
end Kinetic.Layer
