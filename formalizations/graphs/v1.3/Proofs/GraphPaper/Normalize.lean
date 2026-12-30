import GraphPaper.Widths
namespace SC.Width
open scoped Classical
inductive StrictBuild (k : Nat) (lin : Bool) : Vert → Lab → Edge → Prop where
| base {V l E} : (∃ i, V i) → Small V → (∀ i, V i → l i < k) → (∀ i, V i → ¬ E i i) → StrictBuild k lin V l E
| union {U V l m E F} : StrictBuild k lin U l E → StrictBuild k lin V m F →
    (∀ i, U i → ¬ V i) → (lin = true → Small U ∨ Small V) →
    StrictBuild k lin (fun i => U i ∨ V i) (fun i => if U i then l i else m i)
      (fun i j => U i ∧ U j ∧ E i j ∨ V i ∧ V j ∧ F i j)
| rename {V l E a b} : StrictBuild k lin V l E → a < k → b < k →
    StrictBuild k lin V (relab l a b) E
| join {V l E a b} : StrictBuild k lin V l E → a < k → b < k → a ≠ b →
    StrictBuild k lin V l (fun i j => E i j ∨ Join l a b i j)
| ext {U V l m E F} : StrictBuild k lin U l E → (∀ i, U i ↔ V i) →
    (∀ i, V i → l i = m i) → (∀ i j, V i → V j → (E i j ↔ F i j)) →
    StrictBuild k lin V m F
variable {k : Nat} {lin : Bool} {V : Vert} {l : Lab} {E : Edge} {G : Graph}
theorem StrictBuild.original (h : StrictBuild k lin V l E) : Builds k lin V l E := by
  induction h with
  | base _ a b c => exact .base a b c
  | union _ _ a b i j => exact .union i j a b
  | rename _ a b i => exact .rename i a b
  | join _ a b c i => exact .join i a b c
  | ext _ a b c i => exact .ext i a b c
theorem Builds.normalize (h : Builds k lin V l E) (ne : ∃ i, V i) : StrictBuild k lin V l E := by
  induction h with
  | base a b c => exact .base ne a b c
  | @union U V l m E F _ _ a b ih jh =>
    by_cases u : ∃ i, U i
    · by_cases v : ∃ i, V i
      · exact .union (ih u) (jh v) a b
      have nv (i) : ¬ V i := fun t => v ⟨i,t⟩
      apply StrictBuild.ext (ih u)
      · intro i; simp [nv]
      · intro i e; simp [nv] at e; simp [e]
      intro i j r s; simp [nv] at r s; simp [r,s,nv]
    have nu (i) : ¬ U i := fun t => u ⟨i,t⟩
    apply StrictBuild.ext (jh (by simpa [nu] using ne))
    · intro i; simp [nu]
    · intro i _; simp [nu]
    intro i j r s; simp [nu] at r s; simp [nu,r,s]
  | rename _ a b i => exact .rename (i ne) a b
  | join _ a b c i => exact .join (i ne) a b c
  | ext _ a b c i => exact .ext (i (by obtain ⟨x,hx⟩ := ne; exact ⟨x,(a x).mpr hx⟩)) a b c
theorem cw_normal (ne : ∃ i, G.V i) :
    CW k lin G ↔ ∃ l, StrictBuild k lin G.V l G.E :=
  ⟨fun ⟨l,h⟩ => ⟨l,h.normalize ne⟩,fun ⟨l,h⟩ => ⟨l,h.original⟩⟩
def SameParts (G : Graph) (p q : Lab) :=
  ∀ i j, G.V i → G.V j → (p i = p j ↔ q i = q j)
inductive Effective (G : Graph) (k : Nat) : Lab → Prop where
| done {p} : (∀ i j, G.V i → G.V j → p i = p j) → Effective G k p
| step {p q a b} : SameParts G p q → Good G k q → a ≠ b →
    (∃ i, G.V i ∧ q i = a) → (∃ j, G.V j ∧ q j = b) →
    Effective G k (relab q a b) → Effective G k p
theorem Effective.change {p q} (h : SameParts G p q) (e : Effective G k q) :
    Effective G k p := by
  cases e with
  | done a => exact .done (fun i j r s => (h i j r s).mpr (a i j r s))
  | step a b c d f g => exact .step (fun i j r s => (h i j r s).trans (a i j r s)) b c d f g
theorem tw_normal (e : TW k G) :
    ∃ p, (∀ i j, G.V i → G.V j → p i = p j → i = j) ∧ Effective G k p := by
  obtain ⟨p,h,t⟩ := e
  refine ⟨p,h,?_⟩
  clear h
  induction t with
  | done a => exact .done a
  | @step p a b g _ ih =>
    by_cases eq : a=b
    · subst b; apply Effective.change _ ih; intro i j _ _; simp [relab]; split <;> split <;> simp_all
    by_cases u : ∃ i, G.V i ∧ p i = a
    · by_cases v : ∃ i, G.V i ∧ p i = b
      · exact .step (fun _ _ _ _ => Iff.rfl) g eq u v ih
      apply Effective.change _ ih
      intro i j r s
      have ni : p i ≠ b := fun f => v ⟨i,r,f⟩
      have nj : p j ≠ b := fun f => v ⟨j,s,f⟩
      unfold relab; split <;> split <;> simp_all [Ne.symm nj] <;> omega
    apply Effective.change _ ih
    intro i j r s
    simp [relab,show p i ≠ a from fun f => u ⟨i,r,f⟩,show p j ≠ a from fun f => u ⟨j,s,f⟩]
end SC.Width
