import IsingPaper.Blocks
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {A : Mat n K → Prop}
    {s : Scalars K} {x y z : X n} {M Q : Mat n K}

theorem walkMatch (l : StateList L) (c : Closed s L A) (d : ∀ x, A (project s x))
    (e : ∀ x y, Adj x y → A (matchMat s x y))
    (w : Walk x y) : A (matchMat s x y) := by
  induction w with
  | @stay x hx =>
    refine Eq.mpr (congrArg A ?_) (d x)
    funext a b
    have t : ((a=x ∧ b=x) ∨ (a=reflect x ∧ b=reflect x)) ↔ a=b ∧ orbit x a := by
      constructor
      · rintro (p|p)
        · exact ⟨p.1.trans p.2.symm,.inl p.1⟩
        exact ⟨p.1.trans p.2.symm,.inr p.1⟩
      rintro ⟨rfl,p|p⟩
      · exact .inl ⟨p,p⟩
      exact .inr ⟨p,p⟩
    simp only [matchMat,project,t]
  | step _ p r ih => exact matchCompose l c r.source (e _ _ p) ih

theorem allMatches (hn : 6 ≤ n) (l : StateList L) (c : Closed s L A)
    (d : ∀ x, A (project s x)) (e : ∀ x y, Adj x y → A (matchMat s x y))
    (x y : X n) : A (matchMat s x y) := by
  have fromAsym (x y : X n) (a : Asym x) : A (matchMat s x y) := by
    by_cases b : Asym y
    · exact walkMatch l c d e (connected _ hn _ _ a b)
    obtain ⟨z,hz,edge⟩ := fixedNeighbor _ hn _ b
    exact matchCompose l c hz (walkMatch l c d e (connected _ hn _ _ a hz)) (e _ _ edge.symm)
  by_cases a : Asym x
  · exact fromAsym x y a
  obtain ⟨z,hz,edge⟩ := fixedNeighbor _ hn _ a
  exact matchCompose l c hz (e _ _ edge) (fromAsym z y hz)

private theorem byPairs (c : Closed s L A) (g : ∀ x y, A (matchMat s x y))
    (pairs : List (X n × X n)) (M : Mat n K) (m : Equivariance M)
    (support : ∀ i j, (i,j) ∉ pairs → M i j = s.z) : A M := by
  induction pairs generalizing M with
  | nil =>
    refine Eq.mpr (congrArg A ?_) c.1
    funext i j; exact support i j (by simp)
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    let N : Mat n K := fun i j =>
      if (i=x ∧ j=y) ∨ (i=reflect x ∧ j=reflect y) then s.z else M i j
    have flip (i j : X n) : reflect i = j ↔ i = reflect j :=
      ⟨fun h => by rw [← h,refl_refl],fun h => by rw [h,refl_refl]⟩
    have a : Equivariance N := by
      intro i j
      simp only [N,flip,refl_refl,m i j,or_comm]
    have b : ∀ i j, (i,j) ∉ ps → N i j = s.z := by
      intro i j ne
      unfold N; split
      · rfl
      rename_i h
      have t : (i,j) ≠ (x,y) := fun eq => h (.inl (Prod.mk.inj eq))
      exact support _ _ (fun h => ne ((List.mem_cons.mp h).resolve_left t))
    refine Eq.mpr (congrArg A ?_) (c.2.1 _ _ (c.2.2.1 (M x y) _ (g x y)) (ih N a b))
    funext i j
    by_cases d : (i=x ∧ j=y) ∨ (i=reflect x ∧ j=reflect y)
    · simp only [N,matchMat,if_pos d,s.mu,s.az]
      rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      exact m x y
    simp only [N,matchMat,if_neg d,s.mz,s.za]

theorem spanEquivariant (l : StateList L) (c : Closed s L A) (g : ∀ x y, A (matchMat s x y))
    (M : Mat n K) (m : Equivariance M) : A M := by
  refine byPairs c g (L.flatMap (fun x => L.map (Prod.mk x))) M m ?_
  intro i j ne
  exact (ne (List.mem_flatMap.mpr ⟨i,l.2 _,List.mem_map.mpr ⟨j,l.2 _,rfl⟩⟩)).elim

theorem matrixGoal : MatrixGoal := by
  intro n hn K s L l Q A sym edges c q d M m
  have e := fun x y (p : Adj x y) => edgeMatch l c q d sym edges p
  exact spanEquivariant l c (allMatches hn l c d e) M m
end
end Ising
