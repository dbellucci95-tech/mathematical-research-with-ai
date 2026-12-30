import GraphPaper.Paper
namespace SC.Width
variable {G : Graph} {lin : Bool}

/-- Connectivity expressed by absence of a nontrivial cut without crossing edges. -/
def Connected (V : Vert) (E : Edge) : Prop :=
  ∀ C : Vert, (∀ i j, V i → V j → E i j → (C i ↔ C j)) →
  ∀ i j, V i → V j → (C i ↔ C j)

theorem two_complement (h : ExpressionWidth 2 lin G) (d : ¬ Small G.V)
    (c : Connected G.V G.E) : ¬ Connected G.V (fun i j => i ≠ j ∧ ¬ G.E i j) := by
  obtain ⟨l,a⟩ := cw_expression_iff.mpr h
  have t := (co_cw a (by decide)).1
  generalize hv : G.V = V at t
  generalize he : G.E = E at t
  unfold Connected at *
  rw [hv,he] at c
  rw [hv] at d
  cases t with
  | base s => exact False.elim (d s)
  | split s b x y _ _ cross =>
    obtain ⟨i,u,l⟩ := x
    obtain ⟨j,v,r⟩ := y
    intro cc
    by_cases q : b
    · refine r ((cc s ?_ i j u v).mp l)
      intro a t ha ht e
      exact ⟨fun z => Classical.byContradiction fun n => e.2 ((cross a t ha ht z n).1.mpr q),
        fun z => Classical.byContradiction fun n => e.2 ((cross t a ht ha z n).2.mpr q)⟩
    · refine r ((c s ?_ i j u v).mp l)
      intro a t ha ht e
      exact ⟨fun z => Classical.byContradiction fun n => q ((cross a t ha ht z n).1.mp e),
        fun z => Classical.byContradiction fun n => q ((cross t a ht ha z n).2.mp e)⟩

def Twins (G : Graph) (a b : Nat) :=
  ∀ i, G.V i → i ≠ a → i ≠ b → (G.E a i ↔ G.E b i)

theorem first_merger_twins {a b} (ha : G.V a) (hb : G.V b)
    (m : Contractions G 0 (mergeParts Eq a b)) : Twins G a b := by
  intro i hi ia ib
  have sep : ¬ mergeParts Eq a b a i := by simp [mergeParts,Ne.symm ia,Ne.symm ib,ia,ib]
  have no : ¬ Red G (mergeParts Eq a b) a i := by
    cases m with
    | done e => exact fun _ => sep (e a i ha hi)
    | step _ _ _ red _ =>
      obtain ⟨l,h,u⟩ := red a ha
      intro r
      obtain ⟨j,w,_⟩ := u i hi r
      have := List.length_pos_of_mem w
      omega
  have aa : mergeParts Eq a b a a := Or.inl rfl
  have ba : mergeParts Eq a b b a := Or.inr (Or.inr ⟨rfl,rfl⟩)
  have ii : mergeParts Eq a b i i := Or.inl rfl
  exact ⟨fun x => Classical.byContradiction fun y =>
    no ⟨sep,a,i,b,i,ha,hi,hb,hi,aa,ii,ba,ii,x,y⟩,
    fun x => Classical.byContradiction fun y =>
    no ⟨sep,b,i,a,i,hb,hi,ha,hi,ba,ii,aa,ii,x,y⟩⟩

def fourPath : Graph where
  V i := i < 4
  E i j := i+1 = j ∨ j+1 = i
  bounded := ⟨4,fun _ h => h⟩
  symm := fun _ _ h => h.symm
  loop := by intros; omega

theorem path_four_connected :
    Connected fourPath.V fourPath.E ∧
    Connected fourPath.V (fun i j => i ≠ j ∧ ¬ fourPath.E i j) := by
  have all (C : Vert) (a : C 0 ↔ C 1) (b : C 0 ↔ C 2) (c : C 0 ↔ C 3) :
      ∀ i, fourPath.V i → (C 0 ↔ C i) := by
    intro i hi
    have d : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [fourPath] at hi; omega
    rcases d with rfl|rfl|rfl|rfl
    · exact Iff.rfl
    · exact a
    · exact b
    · exact c
  constructor
  · intro C e i j x y
    have a := e 0 1 (by simp [fourPath]) (by simp [fourPath]) (by simp [fourPath])
    have b := a.trans (e 1 2 (by simp [fourPath]) (by simp [fourPath]) (by simp [fourPath]))
    have c := b.trans (e 2 3 (by simp [fourPath]) (by simp [fourPath]) (by simp [fourPath]))
    exact (all C a b c i x).symm.trans (all C a b c j y)
  intro C e i j x y
  have b := e 0 2 (by simp [fourPath]) (by simp [fourPath]) (by simp [fourPath])
  have c := e 0 3 (by simp [fourPath]) (by simp [fourPath]) (by simp [fourPath])
  have a := c.trans (e 3 1 (by simp [fourPath]) (by simp [fourPath]) (by simp [fourPath]))
  exact (all C a b c i x).symm.trans (all C a b c j y)

theorem path_four_no_twins {a b} (ha : fourPath.V a) (hb : fourPath.V b)
    (hne : a ≠ b) : ¬ Twins fourPath a b := by
  intro t
  have i := t 0 (by simp [fourPath])
  have j := t 1 (by simp [fourPath])
  have k := t 2 (by simp [fourPath])
  have l := t 3 (by simp [fourPath])
  simp [fourPath] at ha hb i j k l
  omega
end SC.Width
