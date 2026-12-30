import GraphPaper.Clique
import GraphPaper.Twin
import GraphPaper.Sequence
import GraphPaper.Diagram
namespace SC.Width
open scoped Classical
variable {G H : Graph} {s : Nat → Graph}
structure Slice (G : Graph) where
  side : Vert
  link : Prop
  left : Cog (restrict G side)
  right : Cog (restrict G (fun i => ¬ side i))
  smaller : size (restrict G side) < size G
  smaller' : size (restrict G (fun i => ¬ side i)) < size G
  cross : ∀ i j, G.V i → G.V j → side i → ¬ side j → (G.E i j ↔ link)

theorem split_bad (h : Bad s) (i : Nat) : Nonempty (Slice (s i)) := by
  have large : ¬ Small (s i).V := by
    intro sm
    by_cases q : ∃ v, (s (i+1)).V v
    · obtain ⟨v,x⟩ := q
      apply h.2 i (i+1) (by omega)
      refine ⟨⟨fun _ => v,fun _ => x,fun a b _ => sm _ _ a b,?_⟩⟩
      intro a b y z
      have := sm a b y z
      subst b
      exact iff_of_false ((s (i+1)).loop x) ((s i).loop y)
    exact h.2 (i+1) (i+2) (by omega) ⟨⟨id,fun {i} t => False.elim (q ⟨i,t⟩),
      fun _ _ g => g,fun {i} _ t => False.elim (q ⟨_,t⟩)⟩⟩
  have co : Co (s i).V (s i).E := h.1 i
  cases co with
  | base sm => contradiction
  | split u b a d l r k =>
    obtain ⟨j,y,t⟩ := a
    exact ⟨⟨u,b,l,r,strict d,strict ⟨j,y,fun p => p t⟩,fun i j x y g m => (k i j x y g m).1⟩⟩

theorem glue (a : Slice G) (b : Slice H) (c : a.link ↔ b.link)
    (l : Below (restrict G a.side) (restrict H b.side))
    (r : Below (restrict G (fun i => ¬ a.side i)) (restrict H (fun i => ¬ b.side i))) :
    Below G H := by
  obtain ⟨f⟩ := l
  obtain ⟨g⟩ := r
  let m := fun i => if a.side i then f.f i else g.f i
  have across (i j : Nat) (x : G.V i) (y : G.V j) (p : a.side i) (q : ¬ a.side j) :
      H.E (f.f i) (g.f j) ↔ G.E i j :=
    (b.cross _ _ (f.mem ⟨x,p⟩).1 (g.mem ⟨y,q⟩).1 (f.mem ⟨x,p⟩).2 (g.mem ⟨y,q⟩).2).trans
      (c.symm.trans (a.cross i j x y p q).symm)
  have diff (i j : Nat) (x : G.V i) (y : G.V j) (p : a.side i) (q : ¬ a.side j) :
      f.f i ≠ g.f j := fun z => (g.mem ⟨y,q⟩).2 (z ▸ (f.mem ⟨x,p⟩).2)
  refine ⟨⟨m,?_,?_,?_⟩⟩
  · intro i x
    unfold m; split
    · exact (f.mem ⟨x,by assumption⟩).1
    exact (g.mem ⟨x,by assumption⟩).1
  · intro i j x y
    unfold m; split <;> split
    · exact f.inj ⟨x,by assumption⟩ ⟨y,by assumption⟩
    · exact fun h => False.elim (diff i j x y (by assumption) (by assumption) h)
    · exact fun h => False.elim (diff j i y x (by assumption) (by assumption) h.symm)
    exact g.inj ⟨x,by assumption⟩ ⟨y,by assumption⟩
  · intro i j x y
    unfold m; split <;> split
    · exact f.adj ⟨x,by assumption⟩ ⟨y,by assumption⟩
    · exact across i j x y (by assumption) (by assumption)
    · have u := across j i y x (by assumption) (by assumption)
      have z := (f.mem (i:=j) ⟨y,by assumption⟩).1
      have t := (g.mem (i:=i) ⟨x,by assumption⟩).1
      exact ⟨fun h => G.symm y x (u.mp (H.symm t z h)),fun h => H.symm z t (u.mpr (G.symm x y h))⟩
    exact g.adj ⟨x,by assumption⟩ ⟨y,by assumption⟩

theorem cograph_wqo (s : Nat → Graph) (h : ∀ i, Cog (s i)) :
    ∃ i j, i < j ∧ Below (s i) (s j) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨t,a,m⟩ := min_bad ⟨s,h,fun i j u b => no ⟨i,j,u,b⟩⟩
  let d (i : Nat) := Classical.choice (split_bad a i)
  let L := fun i => restrict (t i) (d i).side
  let R := fun i => restrict (t i) (fun v => ¬ (d i).side v)
  obtain ⟨f,bf,lf⟩ := chain (fun i j => Below (L i) (L j)) (fun _ _ _ => below_trans)
    (child a m L (fun i => (d i).left) (fun i => (d i).smaller) (fun i => ⟨inc _ _⟩))
  obtain ⟨g,bg,rg⟩ := chain (fun i j => Below (R (f i)) (R (f j))) (fun _ _ _ => below_trans)
    (fun p u => child a m R (fun i => (d i).right) (fun i => (d i).smaller') (fun i => ⟨inc _ _⟩)
      _ (bf.comp u))
  let b := fun i => (d (f (g i))).link
  have diff (i j : Nat) (e : i < j) : ¬ (b i ↔ b j) := fun q =>
    a.2 _ _ (bf _ _ (bg _ _ e)) (glue _ _ q (lf _ _ (bg _ _ e)) (rg _ _ e))
  have p := diff 0 1 (by decide)
  have q := diff 1 2 (by decide)
  have r := diff 0 2 (by decide)
  by_cases x : b 0
  · have y : ¬ b 1 := fun z => p (iff_of_true x z)
    have z : ¬ b 2 := fun z => r (iff_of_true x z)
    exact q (iff_of_false y z)
  have y : b 1 := Classical.byContradiction fun z => p (iff_of_false x z)
  have z : b 2 := Classical.byContradiction fun z => r (iff_of_false x z)
  exact q (iff_of_true y z)

theorem cograph_EP {C : Graph → Prop} (hc : Hered C) (h : ∀ G, C G → Cog G) : EP C := by
  intro p _ hm
  apply (criterion hc hm).mpr
  apply Classical.byContradiction
  intro no
  have large (n : Nat) : ∃ G, C G ∧ SMinimal G p ∧ n < size G := by
    apply Classical.byContradiction
    intro g
    refine no ⟨n,?_⟩
    intro G m t u a
    rw [uniq_order a]
    exact Nat.le_of_not_gt (fun z => g ⟨G,t,u,z⟩)
  obtain ⟨f,s⟩ := Classical.axiomOfChoice large
  let seq : Nat → Graph := Nat.rec (f 0) (fun _ x => f (size x))
  have g (i : Nat) : C (seq i) ∧ SMinimal (seq i) p := by
    cases i with
    | zero => exact ⟨(s 0).1,(s 0).2.1⟩
    | succ i => exact ⟨(s (size (seq i))).1,(s (size (seq i))).2.1⟩
  have rise : Inc (fun i => size (seq i)) :=
    propagate (· < ·) (fun _ _ _ => Nat.lt_trans) _ (fun i => (s (size (seq i))).2.2)
  obtain ⟨i,j,d,⟨e⟩⟩ := cograph_wqo seq (fun i => h _ (g i).1)
  exact Nat.not_le_of_lt (rise i j d) (min_bound hc hm e (g j).1 (g i).2.1 (g j).2)

theorem thresholds : (∀ k, k < 3 → ∀ lin, EP (CW k lin)) ∧ EP (TW 0) :=
  ⟨fun _ a _ => cograph_EP (hered_cw _ _) (fun _ ⟨_,u⟩ => (co_cw u (by omega)).1),
    cograph_EP (hered_tw _) (fun _ => tw_zero)⟩
end SC.Width
