import IsingPaper.Interpolation
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {A : Mat n K → Prop}
    {s : Scalars K} {x y z : X n} {M Q : Mat n K}

theorem reflectInj (h : reflect x = reflect y) : x = y := by
  simpa using congrArg reflect h

private theorem pluck (t : Coordinates s) (h : x ∈ L) (f : X n → K) :
    sum s L f = s.add (f x) (sum s (L.erase x) f) := by
  induction L with
  | nil => contradiction
  | cons i l ih =>
    by_cases e : i=x
    · subst i; rw [List.erase_cons_head]; rfl
    rw [List.erase_cons_tail (by simp [e])]
    change s.add (f i) (sum s l f) = s.add (f x) (s.add (f i) (sum s (l.erase x) f))
    rw [ih ((List.mem_cons.mp h).resolve_left (Ne.symm e)),t.assoc,s.comm (f i) (f x),← t.assoc]

theorem sumReindex (t : Coordinates s) (l k : List (X n)) (a : l.Nodup) (b : k.Nodup)
    (same : ∀ i, i ∈ l ↔ reflect i ∈ k) (f g : X n → K) (h : ∀ i, f i = g (reflect i)) :
    sum s l f = sum s k g := by
  induction l generalizing k with
  | nil =>
    symm; apply sum_zero
    intro i hi
    have e := (same (reflect i)).mpr (by simpa using hi)
    contradiction
  | cons i r ih =>
    rw [pluck t ((same i).mp (by simp)) g]
    change s.add (f i) (sum s r f) = _
    rw [h i]
    have d := List.nodup_cons.mp a
    refine congrArg _ (ih _ d.2 (b.erase _) ?_)
    intro j
    by_cases ji : j=i
    · subst j
      exact iff_of_false d.1 b.not_mem_erase
    rw [List.mem_erase_of_ne (mt reflectInj ji),← same]
    simp [ji]

theorem equivariantClosed (t : Coordinates s) (l : StateList L) :
    Closed s L Equivariance := by
  refine ⟨fun _ _ => rfl,?_,?_,?_⟩
  · intro M N m q i j; simp [m i j,q i j]
  · intro a M m i j; simp [m i j]
  intro M N m q i j
  unfold product
  symm
  exact sumReindex t L L l.1 l.1 (fun k => ⟨fun _ => l.2 _,fun _ => l.2 _⟩)
    _ _ (fun k => by simp [m i k,q k j])

theorem diagEquivariant (s : Scalars K) (f : X n → K) (h : ∀ i, f (reflect i) = f i) :
    Equivariance (diagonal s f) := by
  intro i j
  by_cases e : i=j
  · subst j; simp [diagonal,h i]
  simp [diagonal,e,mt reflectInj e]

theorem algebraEquality : AlgebraEquality := by
  intro n hn K s t L l Q sym edges M
  constructor
  · intro g
    apply g Equivariance (equivariantClosed t l) (diagEquivariant s _ (fun _ => rfl)) sym
    intro a
    apply diagEquivariant
    intro i
    exact congrArg t.value ((sameReadout (x:=i) (y:=reflect i)).mpr (.inr rfl) a).symm
  intro m A c one q d
  exact matrixGoal n hn K s L l Q A sym edges c q (interpolate t l c one d) M m

def permutation (s : Scalars K) : Mat n K :=
  fun i j => if reflect i = j then s.u else s.z

theorem commutesIff (s : Scalars K) (l : StateList L) (M : Mat n K) :
    product s L (permutation s) M = product s L M (permutation s) ↔ Equivariance M := by
  have left (i j : X n) : product s L (permutation s) M i j = M (reflect i) j := by
    unfold product
    rw [sum_one _ l.1 (l.2 (reflect i)) (fun k _ ne => by simp [permutation,Ne.symm ne,s.zm])]
    simp [permutation,s.um]
  have right (i j : X n) : product s L M (permutation s) i j = M i (reflect j) := by
    unfold product
    rw [sum_one _ l.1 (l.2 (reflect j)) (fun k _ ne => by
      have no : reflect k ≠ j := by intro e; apply ne; rw [←e,refl_refl]
      simp [permutation,no,s.mz])]
    simp [permutation,s.mu]
  constructor
  · intro eq i j
    rw [←left,eq,right,refl_refl]
  intro eq
  funext i j
  rw [left,right]
  simpa using eq i (reflect j)

theorem dataCommutant (hn : 6 ≤ n) (t : Coordinates s) (l : StateList L)
    (sym : Equivariance Q) (edges : ∀ x y, x ≠ y → (Q x y ≠ s.z ↔ Adj x y)) (M : Mat n K) :
    DataAlgebra s t L Q M ↔ product s L (permutation s) M = product s L M (permutation s) :=
  (algebraEquality n hn K s t L l Q sym edges M).trans (commutesIff s l M).symm

end
end Ising
