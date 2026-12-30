import GraphPaper.Normalize

/- Twin-width on unlabelled partitions. The relation starts at equality.
A single step joins the two classes containing u and v. Red partners
are counted by vertices representing their classes, with no labelling. -/
namespace SC.Width
open scoped Classical
variable {G : Graph} {k : Nat} {R : Edge} {p q : Lab}

def mergeParts (R : Edge) (u v i j : Nat) : Prop :=
  R i j ∨ (R i u ∧ R j v) ∨ (R i v ∧ R j u)

def Red (G : Graph) (R : Edge) (i j : Nat) : Prop :=
  ¬ R i j ∧ ∃ x y u v, G.V x ∧ G.V y ∧ G.V u ∧ G.V v ∧
    R x i ∧ R y j ∧ R u i ∧ R v j ∧ G.E x y ∧ ¬ G.E u v

def RedBound (G : Graph) (k : Nat) (R : Edge) : Prop :=
  ∀ i, G.V i → ∃ l : List Nat, l.length ≤ k ∧
    ∀ j, G.V j → Red G R i j → ∃ t, t ∈ l ∧ G.V t ∧ R t j

inductive Contractions (G : Graph) (k : Nat) : Edge → Prop where
| done {R} : (∀ i j, G.V i → G.V j → R i j) → Contractions G k R
| step {R u v} : G.V u → G.V v → ¬ R u v → RedBound G k R →
    Contractions G k (mergeParts R u v) → Contractions G k R

def Names (G : Graph) (R : Edge) (p : Lab) :=
  ∀ i j, G.V i → G.V j → (R i j ↔ p i = p j)

theorem names_merge (h : Names G R p) {u v} (hu : G.V u) (hv : G.V v) :
    Names G (mergeParts R u v) (relab p (p u) (p v)) := by
  intro i j hi hj
  unfold mergeParts relab
  rw [h i j hi hj, h i u hi hu, h j v hj hv, h i v hi hv, h j u hj hu]
  split <;> split <;> omega

theorem red_iff (h : Names G R p) {i j} (hi : G.V i) (hj : G.V j) :
    Red G R i j ↔ Mixed G p (p i) (p j) := by
  constructor
  · rintro ⟨d,x,y,u,v,a,b,c,e,r,s,t,w,A,B⟩
    exact ⟨mt (h i j hi hj).mpr d,x,y,u,v,a,b,c,e,(h x i a hi).mp r,(h y j b hj).mp s,
      (h u i c hi).mp t,(h v j e hj).mp w,A,B⟩
  · rintro ⟨d,x,y,u,v,a,b,c,e,r,s,t,w,A,B⟩
    exact ⟨mt (h i j hi hj).mp d,x,y,u,v,a,b,c,e,(h x i a hi).mpr r,(h y j b hj).mpr s,
      (h u i c hi).mpr t,(h v j e hj).mpr w,A,B⟩

theorem red_bound_iff (h : Names G R p) : RedBound G k R ↔ Good G k p := by
  constructor
  · intro red a
    by_cases w : ∃ i, G.V i ∧ p i = a
    · obtain ⟨i,hi,rfl⟩ := w
      obtain ⟨l,hl,e⟩ := red i hi
      refine ⟨l.map p,by simpa using hl,?_⟩
      intro b r
      have save := r
      obtain ⟨_,x,j,_,_,_,hj,_,_,_,eq,_⟩ := r
      subst b
      obtain ⟨t,mt,ht,rt⟩ := e j hj ((red_iff h hi hj).mpr save)
      exact List.mem_map.mpr ⟨t,mt,(h t j ht hj).mp rt⟩
    · refine ⟨[],Nat.zero_le _,?_⟩
      rintro b ⟨_,x,_,_,_,hx,_,_,_,eq,_⟩
      exact False.elim (w ⟨x,hx,eq⟩)
  · intro good i hi
    obtain ⟨l,hl,e⟩ := good (p i)
    let rep := fun b => if w : ∃ j, G.V j ∧ p j = b then Classical.choose w else i
    refine ⟨l.map rep,by simpa using hl,?_⟩
    intro j hj r
    have w : ∃ j', G.V j' ∧ p j' = p j := ⟨j,hj,rfl⟩
    have rr : G.V (rep (p j)) ∧ p (rep (p j)) = p j := by
      simpa only [rep,dif_pos w] using Classical.choose_spec w
    exact ⟨rep (p j),List.mem_map.mpr ⟨p j,e _ ((red_iff h hi hj).mp r),rfl⟩,
      rr.1,(h _ _ rr.1 hj).mpr rr.2⟩

theorem Effective.unlabel (m : Effective G k p) (e : Names G R p) : Contractions G k R := by
  induction m generalizing R with
  | done a => exact .done (fun i j r s => (e i j r s).mpr (a i j r s))
  | @step p q a b h g d x y _ ih =>
    obtain ⟨u,hu,rfl⟩ := x
    obtain ⟨v,hv,rfl⟩ := y
    have eq : Names G R q := fun i j r s => (e i j r s).trans (h i j r s)
    exact .step hu hv (mt (eq u v hu hv).mp d) ((red_bound_iff eq).mpr g)
      (ih (names_merge eq hu hv))

theorem Contractions.label (m : Contractions G k R) (e : Names G R p) : Merges G k p := by
  induction m generalizing p with
  | done a => exact .done (fun i j r s => (e i j r s).mp (a i j r s))
  | step a b _ g _ ih =>
    exact .step ((red_bound_iff e).mp g) (ih (names_merge e a b))

theorem tw_partition_iff : TW k G ↔ Contractions G k Eq := by
  constructor
  · intro t
    obtain ⟨p,h,m⟩ := tw_normal t
    exact m.unlabel fun i j r s => ⟨congrArg p,h i j r s⟩
  · intro t
    exact ⟨id,fun _ _ _ _ e => e,t.label (fun _ _ _ _ => Iff.rfl)⟩
end SC.Width
