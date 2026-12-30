import GraphPaper.Normalize

/- Literal expression trees for clique-width. In the linear case a child
of each union must itself be a vertex leaf, not a larger unary expression
which happens to yield a singleton. -/
namespace SC.Width
open scoped Classical
inductive Term where
| vertex (i a : Nat)
| union (x y : Term)
| rename (a b : Nat) (x : Term)
| join (a b : Nat) (x : Term)

def Term.leaf : Term → Prop
| .vertex _ _ => True
| _ => False

inductive Produces (k : Nat) (lin : Bool) : Term → Vert → Lab → Edge → Prop where
| vertex {i a V l E} : V i → Small V → a < k → l i = a → ¬ E i i →
    Produces k lin (.vertex i a) V l E
| union {x y U V l m E F} : Produces k lin x U l E → Produces k lin y V m F →
    (∀ i, U i → ¬ V i) → (lin = true → x.leaf ∨ y.leaf) →
    Produces k lin (.union x y) (fun i => U i ∨ V i) (fun i => if U i then l i else m i)
      (fun i j => U i ∧ U j ∧ E i j ∨ V i ∧ V j ∧ F i j)
| rename {x V l E a b} : Produces k lin x V l E → a < k → b < k →
    Produces k lin (.rename a b x) V (relab l a b) E
| join {x V l E a b} : Produces k lin x V l E → a < k → b < k → a ≠ b →
    Produces k lin (.join a b x) V l (fun i j => E i j ∨ Join l a b i j)
| ext {x U V l m E F} : Produces k lin x U l E → (∀ i, U i ↔ V i) →
    (∀ i, V i → l i = m i) → (∀ i j, V i → V j → (E i j ↔ F i j)) →
    Produces k lin x V m F

def ExpressionWidth (k : Nat) (lin : Bool) (G : Graph) :=
  (¬ ∃ i, G.V i) ∨ ∃ x l, Produces k lin x G.V l G.E

variable {k : Nat} {lin : Bool} {V : Vert} {l : Lab} {E : Edge} {x : Term} {G : Graph}
theorem Produces.strict (h : Produces k lin x V l E) :
    StrictBuild k lin V l E ∧ (x.leaf → Small V) := by
  induction h with
  | @vertex i a V l E v s b eq e =>
    refine ⟨.base ⟨i,v⟩ s ?_ ?_,fun _ => s⟩
    · intro j u
      rw [s j i u v,eq]
      exact b
    · intro j u
      rw [s j i u v]
      exact e
  | union _ _ d h i j => exact ⟨.union i.1 j.1 d (fun b => (h b).imp i.2 j.2),False.elim⟩
  | rename _ a b i => exact ⟨.rename i.1 a b,False.elim⟩
  | join _ a b c i => exact ⟨.join i.1 a b c,False.elim⟩
  | ext _ a b c i =>
    exact ⟨.ext i.1 a b c,fun f j t u v => i.2 f j t ((a _).mpr u) ((a _).mpr v)⟩

theorem StrictBuild.valid (h : StrictBuild k lin V l E) :
    (∃ i, V i) ∧ (∀ i, V i → l i < k) ∧ (∀ i, V i → ¬ E i i) := by
  induction h with
  | base ne _ b c => exact ⟨ne,b,c⟩
  | union _ _ _ _ i j =>
    obtain ⟨x,hx⟩ := i.1
    refine ⟨⟨x,Or.inl hx⟩,?_,?_⟩
    · intro v hv
      dsimp only
      split
      · exact i.2.1 _ (by assumption)
      exact j.2.1 _ (hv.resolve_left (by assumption))
    · rintro a _ (⟨b,_,e⟩|⟨b,_,e⟩)
      · exact i.2.2 a b e
      · exact j.2.2 a b e
  | rename _ _ b i =>
    refine ⟨i.1,?_,i.2.2⟩
    intro v hv
    unfold relab
    split
    · exact b
    exact i.2.1 _ hv
  | join _ _ _ d i =>
    refine ⟨i.1,i.2.1,?_⟩
    rintro v hv (e|⟨u,w⟩|⟨u,w⟩)
    · exact i.2.2 v hv e
    · exact d (u.symm.trans w)
    exact d (w.symm.trans u)
  | ext _ a b c i =>
    obtain ⟨x,hx⟩ := i.1
    refine ⟨⟨x,(a _).mp hx⟩,fun v hv => ?_,fun v hv e =>
      i.2.2 v ((a v).mpr hv) ((c v v hv hv).mpr e)⟩
    rw [← b v hv]
    exact i.2.1 v ((a v).mpr hv)

theorem StrictBuild.single (h : StrictBuild k lin V l E) (s : Small V) :
    ∃ x, Produces k lin x V l E ∧ x.leaf := by
  obtain ⟨⟨i,v⟩,b,e⟩ := h.valid
  exact ⟨.vertex i (l i),.vertex v s (b _ v) rfl (e _ v),trivial⟩

theorem StrictBuild.term (h : StrictBuild k lin V l E) : ∃ x, Produces k lin x V l E := by
  induction h with
  | base ne s b c =>
    obtain ⟨i,v⟩ := ne
    exact ⟨_,.vertex v s (b _ v) rfl (c _ v)⟩
  | union a b d h i j =>
    obtain ⟨x,hx⟩ := i
    obtain ⟨y,hy⟩ := j
    by_cases lin' : lin = true
    · rcases h lin' with sm|sm
      · obtain ⟨z,hz,f⟩ := a.single sm
        exact ⟨_,.union hz hy d (fun _ => Or.inl f)⟩
      obtain ⟨z,hz,f⟩ := b.single sm
      exact ⟨_,.union hx hz d (fun _ => Or.inr f)⟩
    exact ⟨_,.union hx hy d (fun t => False.elim (lin' t))⟩
  | rename _ a b i =>
    obtain ⟨x,hx⟩ := i
    exact ⟨_,.rename hx a b⟩
  | join _ a b c i =>
    obtain ⟨x,hx⟩ := i
    exact ⟨_,.join hx a b c⟩
  | ext _ a b c i =>
    obtain ⟨x,hx⟩ := i
    exact ⟨_,.ext hx a b c⟩

theorem cw_expression_iff : CW k lin G ↔ ExpressionWidth k lin G := by
  constructor
  · intro h
    by_cases ne : ∃ i, G.V i
    · obtain ⟨l,r⟩ := (cw_normal ne).mp h
      obtain ⟨x,hx⟩ := r.term
      exact Or.inr ⟨x,l,hx⟩
    exact Or.inl ne
  · rintro (e|⟨x,l,h⟩)
    · exact ⟨id,.base (fun i _ v _ => False.elim (e ⟨i,v⟩))
        (fun i v => False.elim (e ⟨i,v⟩)) (fun _ v => G.loop v)⟩
    exact ⟨l,h.strict.1.original⟩
end SC.Width
