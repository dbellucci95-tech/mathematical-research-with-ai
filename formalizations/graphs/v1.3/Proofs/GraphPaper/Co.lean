import GraphPaper.Widths
namespace SC.Width
variable {k n : Nat} {lin : Bool} {V W U : Vert} {l : Lab} {E F : Edge} {G : Graph}
inductive Co : Vert → Edge → Prop where
| base {V E} : Small V → Co V E
| split {V E} (s : Vert) (b : Prop) : (∃ i, V i ∧ s i) → (∃ i, V i ∧ ¬ s i) →
    Co (fun i => V i ∧ s i) E → Co (fun i => V i ∧ ¬ s i) E →
    (∀ i j, V i → V j → s i → ¬ s j → (E i j ↔ b) ∧ (E j i ↔ b)) → Co V E

theorem Co.combine (s : Vert) (b : Prop) (h : Co (fun i => V i ∧ s i) E)
    (g : Co (fun i => V i ∧ ¬ s i) E)
    (e : ∀ i j, V i → V j → s i → ¬ s j → (E i j ↔ b) ∧ (E j i ↔ b)) : Co V E := by
  by_cases a : ∃ i, V i ∧ s i
  · by_cases d : ∃ i, V i ∧ ¬ s i
    · exact .split s b a d h g e
    · have eq : (fun i => V i ∧ s i) = V :=
        funext fun i => propext ⟨And.left,fun q => ⟨q,Classical.byContradiction fun t => d ⟨i,q,t⟩⟩⟩
      rw [eq] at h; exact h
  · have eq : (fun i => V i ∧ ¬ s i) = V :=
      funext fun i => propext ⟨And.left,fun q => ⟨q,fun t => a ⟨i,q,t⟩⟩⟩
    rw [eq] at g; exact g

theorem Co.restrict (h : Co V E) (v : ∀ i, W i → V i)
    (e : ∀ i j, W i → W j → (E i j ↔ F i j)) : Co W F := by
  induction h generalizing W with
  | base a => exact .base fun i j x y => a i j (v i x) (v j y)
  | split s b _ _ _ _ u ih jh =>
    refine .combine s b (ih (fun _ x => ⟨v _ x.1,x.2⟩) (fun _ _ x y => e _ _ x.1 y.1))
      (jh (fun _ x => ⟨v _ x.1,x.2⟩) (fun _ _ x y => e _ _ x.1 y.1)) ?_
    intro i j x y t f
    rw [← e _ _ x y,← e _ _ y x]
    exact u _ _ (v _ x) (v _ y) t f
theorem co_cw (h : Builds k lin V l E) (hk : k ≤ 2) :
    Co V E ∧ ∀ i, V i → l i < k := by
  induction h with
  | base a b _ => exact ⟨.base a,b⟩
  | ext _ u v w ih =>
    exact ⟨ih.1.restrict (fun i => (u i).mpr) w,fun i t => v i t ▸ ih.2 i ((u i).mpr t)⟩
  | @rename V l E a b _ _ hb ih =>
    refine ⟨ih.1,fun i t => ?_⟩
    unfold relab; split <;> first | assumption | exact ih.2 i t
  | @union U V l m E F _ _ dis _ ih jh =>
    refine ⟨.combine U False ?_ ?_ ?_,?_⟩
    · exact ih.1.restrict (fun _ x => x.2)
        (fun i j x y => by simp [x.2,y.2,dis _ x.2])
    · have p : ∀ i, (U i ∨ V i) ∧ ¬ U i → V i := fun _ h => h.1.resolve_left h.2
      exact jh.1.restrict p (fun i j x y => by simp [p _ x,p _ y,x.2])
    · intro i j _ _ u v; simp [v,dis _ u]
    · intro i x
      dsimp only
      split
      · exact ih.2 _ (by assumption)
      · exact jh.2 _ (x.resolve_left (by assumption))
  | @join V l E a b _ ha hb ne ih =>
    have two (i : Nat) (x : V i) : l i = a ∨ l i = b := by have := ih.2 i x; omega
    refine ⟨.combine (fun i => l i = a) True ?_ ?_ ?_,ih.2⟩
    · exact ih.1.restrict (fun _ x => x.1)
        (fun i j x y => by simp [Join,x.2,y.2,ne])
    · exact ih.1.restrict (fun _ x => x.1)
        (fun i j x y => by simp [Join,x.2,y.2])
    · intro i j x y u v; simp [Join,u,(two _ y).resolve_left v]
theorem co_tw {p : Lab} (h : Merges G 0 p)
    (a : ∀ c, Co (fun i => G.V i ∧ p i = c) G.E) : Co G.V G.E := by
  induction h with
  | @done p last =>
    by_cases v : ∃ i, G.V i
    · obtain ⟨i,hi⟩ := v
      exact (a (p i)).restrict (fun j hj => ⟨hj,last j i hj hi⟩) (fun _ _ _ _ => Iff.rfl)
    exact .base fun i _ hi _ => False.elim (v ⟨i,hi⟩)
  | @step p x y good _ ih =>
    apply ih
    intro c
    let B := ∃ i j, G.V i ∧ G.V j ∧ p i = x ∧ p j = c ∧ G.E i j
    have right (v : Nat) (hv : G.V v ∧ relab p x y v = c) (u : p v ≠ x) :
        p v = c := by simpa [relab,u] using hv.2
    refine .combine (fun i => p i = x) B
      ((a x).restrict (fun i t => ⟨t.1.1,t.2⟩) (fun _ _ _ _ => Iff.rfl))
      ((a c).restrict (fun i t => ⟨t.1.1,right i t.1 t.2⟩) (fun _ _ _ _ => Iff.rfl)) ?_
    intro i j u v l r
    have q := right j v r
    have eq : G.E i j ↔ B := by
      refine ⟨fun m => ⟨i,j,u.1,v.1,l,q,m⟩,?_⟩
      rintro ⟨a,b,ha,hb,jx,jc,e⟩
      apply Classical.byContradiction
      intro g
      obtain ⟨t,d,z⟩ := good x
      have m := z c ⟨fun f => r (q.trans f.symm),a,b,i,j,ha,hb,u.1,v.1,jx,jc,l,q,e,g⟩
      have := List.length_pos_of_mem m
      omega
    exact ⟨eq,⟨fun h => eq.mp (G.symm v.1 u.1 h),fun h => G.symm u.1 v.1 (eq.mpr h)⟩⟩
theorem tw_zero (h : TW 0 G) : Co G.V G.E := by
  obtain ⟨p,h,g⟩ := h
  exact co_tw g (fun _ => .base (fun _ _ i j => h _ _ i.1 j.1 (i.2.trans j.2.symm)))

def P4 (V : Vert) (E : Edge) := ∃ a b c d,
  V a ∧ V b ∧ V c ∧ V d ∧ a ≠ b ∧ E a b ∧ E b c ∧ E c d ∧ ¬ E a c ∧ ¬ E a d ∧ ¬ E b d

theorem Co.free (h : Co V E) : ¬ P4 V E := by
  induction h with
  | base s =>
    rintro ⟨a,b,_,_,x,y,_,_,d,_⟩
    exact d (s a b x y)
  | @split V E s t _ _ _ _ cross ih jh =>
    rintro ⟨a,b,c,d,x,y,z,w,ne,ab,bc,cd,ac,ad,bd⟩
    have same (i j : Nat) (u : V i) (v : V j) (e : ¬ (E i j ↔ t)) : s i ↔ s j :=
      ⟨fun g => Classical.byContradiction fun k => e (cross i j u v g k).1,
       fun g => Classical.byContradiction fun k => e (cross j i v u g k).2⟩
    have eq : (s a ↔ s b) ∧ (s b ↔ s c) ∧ (s c ↔ s d) := by
      by_cases q : t
      · have u := same a c x z (fun h => ac (h.mpr q))
        have v := same a d x w (fun h => ad (h.mpr q))
        have m := same b d y w (fun h => bd (h.mpr q))
        exact ⟨v.trans m.symm,m.trans (v.symm.trans u),u.symm.trans v⟩
      exact ⟨same a b x y (fun h => q (h.mp ab)),same b c y z (fun h => q (h.mp bc)),
        same c d z w (fun h => q (h.mp cd))⟩
    obtain ⟨u,v,m⟩ := eq
    by_cases p : s a
    · exact ih ⟨a,b,c,d,⟨x,p⟩,⟨y,u.mp p⟩,⟨z,v.mp (u.mp p)⟩,⟨w,m.mp (v.mp (u.mp p))⟩,
        ne,ab,bc,cd,ac,ad,bd⟩
    exact jh ⟨a,b,c,d,⟨x,p⟩,⟨y,mt u.mpr p⟩,⟨z,mt v.mpr (mt u.mpr p)⟩,
      ⟨w,mt m.mpr (mt v.mpr (mt u.mpr p))⟩,ne,ab,bc,cd,ac,ad,bd⟩

theorem host_path (hn : 3 ≤ n) : P4 (host n).V (host n).E := by
  refine ⟨0,5,6,7,?_⟩
  simp [host,edges]
  omega
end SC.Width
