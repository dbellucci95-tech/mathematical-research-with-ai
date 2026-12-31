import IsingPaper.Cube
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {A : Mat n K → Prop}
    {s : Scalars K} {x y z : X n} {M Q : Mat n K}

theorem sum_zero (f : X n → K) (h : ∀ i, i ∈ L → f i = s.z) :
    sum s L f = s.z := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    change s.add (f i) (sum s l f) = _
    rw [h i (by simp),s.za,ih (fun j hj => h j (by simp [hj]))]

theorem sum_one (f : X n → K) (d : L.Nodup) (m : x ∈ L)
    (h : ∀ i, i ∈ L → i ≠ x → f i = s.z) : sum s L f = f x := by
  induction L with
  | nil => contradiction
  | cons i l ih =>
    have u := List.nodup_cons.mp d
    change s.add (f i) (sum s l f) = _
    by_cases e : i=x
    · subst i
      rw [sum_zero f (fun j hj => h j (by simp [hj]) (fun a => u.1 (a ▸ hj))),s.az]
    rw [h i (by simp) e, s.za]
    exact ih u.2 ((List.mem_cons.mp m).resolve_left (Ne.symm e)) (fun j hj => h j (by simp [hj]))

private theorem sum_two (f : X n → K) (d : L.Nodup) (m : x ∈ L) (q : y ∈ L) (ne : x ≠ y)
    (h : ∀ i, i ∈ L → i ≠ x → i ≠ y → f i = s.z) :
    sum s L f = s.add (f x) (f y) := by
  induction L with
  | nil => contradiction
  | cons i l ih =>
    have u := List.nodup_cons.mp d
    change s.add (f i) (sum s l f) = _
    by_cases e : i=x
    · subst i
      rw [sum_one f u.2 ((List.mem_cons.mp q).resolve_left (Ne.symm ne))
        (fun j hj => h j (by simp [hj]) (fun a => u.1 (a ▸ hj)))]
    have xl := (List.mem_cons.mp m).resolve_left (Ne.symm e)
    by_cases g : i=y
    · subst i
      rw [sum_one f u.2 xl (fun j hj je => h j (by simp [hj]) je (fun a => u.1 (a ▸ hj))),s.comm]
    rw [h i (by simp) e g, s.za]
    exact ih u.2 xl ((List.mem_cons.mp q).resolve_left (Ne.symm g))
      (fun j hj => h j (by simp [hj]))

theorem cutting (l : StateList L) (s : Scalars K) (x y : X n) (M : Mat n K) :
    product s L (product s L (project s x) M) (project s y) =
      fun i j => if orbit x i ∧ orbit y j then M i j else s.z := by
  funext i j
  unfold product
  rw [sum_one _ l.1 (l.2 j) (fun k _ ne => by simp [project,ne,s.mz])]
  rw [sum_one _ l.1 (l.2 i) (fun k _ ne => by simp [project,Ne.symm ne,s.zm])]
  by_cases a : orbit x i <;> by_cases b : orbit y j <;>
    simp [project,a,b,s.mu,s.um,s.zm,s.mz]

private theorem matchProd (l : StateList L) (hy : Asym y) (x z : X n) :
    product s L (matchMat s x y) (matchMat s y z) =
    fun i j => s.add (if i=x ∧ j=z then s.u else s.z)
      (if i=reflect x ∧ j=reflect z then s.u else s.z) := by
  funext i j
  unfold product
  rw [sum_two _ l.1 (l.2 y) (l.2 (reflect y)) hy.ne
    (fun k _ a b => by simp [matchMat,a,b,s.zm])]
  have calcTerm (p q : Prop) [Decidable p] [Decidable q] :
      s.mul (if p then s.u else s.z) (if q then s.u else s.z) =
      (if p ∧ q then s.u else s.z) := by
    by_cases a : p <;> by_cases b : q <;> simp [a,b,s.um,s.zm]
  simp [matchMat,hy.ne,Ne.symm hy.ne,calcTerm]

theorem matchCompose (l : StateList L) (c : Closed s L A) (hy : Asym y)
    (p : A (matchMat s x y)) (q : A (matchMat s y z)) : A (matchMat s x z) := by
  have t := c.2.2.2 _ _ p q
  rw [matchProd l hy] at t
  by_cases f : x = reflect x ∧ z = reflect z
  · obtain ⟨a,ha⟩ := s.half
    have e := c.2.2.1 a _ t
    refine Eq.mpr (congrArg A ?_) e
    funext i j
    by_cases d : i=x ∧ j=z <;>
      simp only [matchMat,←f.1,←f.2,or_self,d,if_true,if_false,ha,s.az,s.mz,and_self]
  refine Eq.mpr (congrArg A ?_) t
  funext i j
  by_cases d : i=x ∧ j=z
  · have ne : ¬ (i=reflect x ∧ j=reflect z) :=
      fun w => f ⟨d.1.symm.trans w.1,d.2.symm.trans w.2⟩
    simp [matchMat,d,ne,s.az,f]
  simp [matchMat,d,s.za]

private theorem supportEdge (e : Adj x y) :
    ¬ orbit y x := by
  rintro (eq|eq)
  · exact e.ne eq
  have no : ∀ i : Fin n, y i = y (rev i) := by
    obtain ⟨a,_,t⟩ := e
    intro i
    by_cases h : i = a
    · by_cases j : rev i = a
      · exact congrArg y (h.trans j.symm)
      have := t (rev i) j
      rwa [eq,reflect,rev_rev] at this
    have := t i h
    rw [eq] at this
    exact this.symm
  exact e.ne (eq.trans (funext fun i => (no i).symm))

private theorem crossValue
    (edges : ∀ x y, x ≠ y → (Q x y ≠ s.z ↔ Adj x y))
    (p : Adj x y) (a : Asym x) (b : Asym y) : Q x (reflect y) = s.z :=
  Classical.byContradiction fun e => uniqueMatching _ x y a b p
    ((edges x _ (fun h => supportEdge p (.inr h))).mp e)

theorem edgeMatch (l : StateList L) (c : Closed s L A) (q : A Q)
    (d : ∀ x, A (project s x)) (sym : Equivariance Q)
    (edges : ∀ x y, x ≠ y → (Q x y ≠ s.z ↔ Adj x y))
    (p : Adj x y) : A (matchMat s x y) := by
  have t := c.2.2.2 _ _ (c.2.2.2 _ _ (d x) q) (d y)
  rw [cutting l] at t
  obtain ⟨u,h⟩ := s.inv _ ((edges x y p.ne).mpr p)
  have f := c.2.2.1 u _ t
  refine Eq.mpr (congrArg A ?_) f
  funext i j
  by_cases g : orbit x i ∧ orbit y j
  · rw [if_pos g]
    rcases g with ⟨ei|ei,ej|ej⟩ <;> subst i <;> subst j
    · simp [matchMat,h]
    · by_cases a : Asym x
      · by_cases b : Asym y
        · simp [matchMat,a.ne,Ne.symm b.ne,crossValue edges p a b,s.mz]
        simp [matchMat,fixed b,h]
      have e : Q x (reflect y) = Q x y := by simpa [fixed a] using sym x y
      simp [matchMat,fixed a,e,h]
    · by_cases a : Asym x
      · by_cases b : Asym y
        · have e := sym x (reflect y)
          rw [refl_refl,crossValue edges p a b] at e
          simp [matchMat,Ne.symm a.ne,b.ne,e,s.mz]
        have e : Q (reflect x) y = Q x y := by simpa [fixed b] using sym x y
        simp [matchMat,fixed b,e,h]
      simp [matchMat,fixed a,h]
    · simp [matchMat,sym x y,h]
  have no : ¬ ((i=x ∧ j=y) ∨ (i=reflect x ∧ j=reflect y)) := by
    rintro (r|r)
    · exact g ⟨.inl r.1,.inl r.2⟩
    exact g ⟨.inr r.1,.inr r.2⟩
  simp [matchMat,no,g,s.mz]
end
end Ising
