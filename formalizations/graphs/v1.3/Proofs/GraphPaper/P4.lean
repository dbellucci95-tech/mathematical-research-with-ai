import GraphPaper.Wqo
namespace SC.Width
variable {G : Graph} {x y v z : Nat}
private def NoCut (G : Graph) := ∀ (T : Vert) (b : Prop), (∃ x, G.V x ∧ T x) →
  (∃ y, G.V y ∧ ¬ T y) →
  ∃ x y, G.V x ∧ G.V y ∧ T x ∧ ¬ T y ∧ ¬ (G.E x y ↔ b)

private theorem symm (u : G.V x) (w : G.V y) : G.E x y ↔ G.E y x :=
  ⟨G.symm u w,G.symm w u⟩
private theorem obstruction {b : Prop} (a : G.V x) (c : G.V y) (d : G.V v) (e : G.V z)
    (u : G.E v x ↔ b) (p : ¬ (G.E x y ↔ b)) (q : ¬ (G.E v y ↔ b))
    (r : ¬ (G.E v z ↔ b)) (l : G.E x z ↔ b) (m : G.E y z ↔ b) : P4 G.V G.E := by
  by_cases t : b
  · have vx := u.mpr t
    have ne : v ≠ x := fun h => G.loop a (h ▸ vx)
    exact ⟨v,x,z,y,d,a,e,c,ne,vx,l.mpr t,G.symm c e (m.mpr t),
      fun h => r (iff_of_true h t),fun h => q (iff_of_true h t),fun h => p (iff_of_true h t)⟩
  have xy : G.E x y := Classical.byContradiction fun h => p (iff_of_false h t)
  have vy : G.E v y := Classical.byContradiction fun h => q (iff_of_false h t)
  have vz : G.E v z := Classical.byContradiction fun h => r (iff_of_false h t)
  exact ⟨x,y,v,z,a,c,d,e,fun h => G.loop c (h ▸ xy),xy,G.symm d c vy,vz,
    fun h => t (u.mp (G.symm a d h)),mt l.mp t,mt m.mp t⟩

private theorem differ (no : NoCut G) (free : ¬ P4 G.V G.E) (hv : G.V v)
    (S : Vert) (b : Prop) (nz : ∃ i, (G.V i ∧ i ≠ v) ∧ ¬ S i)
    (cross : ∀ i j, G.V i → G.V j → i ≠ v → j ≠ v → S i → ¬ S j → (G.E i j ↔ b))
    (a : G.V x) (xv : x ≠ v) (sx : S x) : ¬ (G.E v x ↔ b) := by
  intro vx
  obtain ⟨z,t,hz,ht,⟨zv,sz⟩,nt,bad⟩ := no (fun i => i ≠ v ∧ ¬ S i) b
    (by obtain ⟨i,⟨u,p⟩,q⟩ := nz; exact ⟨i,u,p,q⟩) ⟨v,hv,fun h => h.1 rfl⟩
  have eq : t = v := by
    apply Classical.byContradiction
    intro tv
    have st : S t := Classical.byContradiction fun h => nt ⟨tv,h⟩
    exact bad ((symm hz ht).trans (cross t z ht hz tv zv st sz))
  subst t
  obtain ⟨j,y,hj,hy,⟨jv,sj,r⟩,ny,d⟩ := no (fun i => i ≠ v ∧ S i ∧ (G.E v i ↔ b)) b
    ⟨x,a,xv,sx,vx⟩ ⟨v,hv,fun h => h.1 rfl⟩
  have yv : y ≠ v := by
    intro w; subst y
    exact d ((symm hj hv).trans r)
  have sy := Classical.byContradiction (show ¬ ¬ S y from fun g => d (cross j y hj hy jv yv sj g))
  exact free (obstruction hj hy hv hz r d (fun m => ny ⟨yv,sy,m⟩)
    (fun m => bad ((symm hz hv).trans m)) (cross j z hj hz jv zv sj sz) (cross y z hy hz yv zv sy sz))

private theorem no_cut_false (no : NoCut G) (free : ¬ P4 G.V G.E) (hv : G.V v)
    (u : ∃ i, G.V i ∧ i ≠ v) (h : Co (fun i => G.V i ∧ i ≠ v) G.E) : False := by
  have singleton (b : Prop) (e : ∀ i, G.V i → i ≠ v → (G.E v i ↔ b)) : False := by
    obtain ⟨i,j,_,t,rfl,p,g⟩ := no (fun i => i = v) b ⟨v,hv,rfl⟩ u
    exact g (e j t p)
  cases h with
  | base sm =>
    obtain ⟨i,a,x⟩ := u
    exact singleton (G.E v i) (fun j y z => by rw [sm j i ⟨y,z⟩ ⟨a,x⟩])
  | split s b l r _ _ c =>
    apply singleton (¬ b)
    intro i y z
    have d : ¬ (G.E v i ↔ b) := by
      by_cases q : s i
      · exact differ no free hv s b r (fun i j a u f g t w => (c i j ⟨a,f⟩ ⟨u,g⟩ t w).1) y z q
      apply differ no free hv (fun i => ¬ s i) b _ _ y z q
      · obtain ⟨k,w,t⟩ := l
        exact ⟨k,w,fun a => a t⟩
      intro i j a u f g t w
      exact (c j i ⟨u,g⟩ ⟨a,f⟩ (Classical.byContradiction w) t).2
    exact ⟨fun h t => d (iff_of_true h t),fun t => Classical.byContradiction fun h => d (iff_of_false h t)⟩
theorem p4free_co (free : ¬ P4 G.V G.E) : Cog G := by
  generalize he : size G = n
  induction n using Nat.strongRecOn generalizing G with
  | ind n ih =>
    have sub (T : Vert) (d : ∃ i, G.V i ∧ ¬ T i) : Cog (restrict G T) := by
      refine ih _ (he ▸ strict d) (G:=restrict G T) ?_ rfl
      rintro ⟨i,j,k,l,a,b,c,d,h⟩
      exact free ⟨i,j,k,l,a.1,b.1,c.1,d.1,h⟩
    by_cases small : Small G.V
    · exact Co.base small
    obtain ⟨v,u,hv,hu,ne⟩ := (show ∃ v u, G.V v ∧ G.V u ∧ v ≠ u from by
      apply Classical.byContradiction
      intro h
      exact small (fun i j x y => Classical.byContradiction fun d => h ⟨i,j,x,y,d⟩))
    apply Classical.byContradiction
    intro notCo
    have no : NoCut G := by
      intro S b l r
      apply Classical.byContradiction
      intro g
      obtain ⟨i,x,t⟩ := l
      refine notCo (Co.split S b ⟨i,x,t⟩ r (sub S r)
        (sub (fun j => ¬ S j) ⟨i,x,fun q => q t⟩) ?_)
      intro j k y z p q
      have c : G.E j k ↔ b := Classical.byContradiction fun h => g ⟨j,k,y,z,p,q,h⟩
      exact ⟨c,(symm z y).trans c⟩
    exact no_cut_false no free hv ⟨u,hu,ne.symm⟩ (sub (fun i => i ≠ v) ⟨v,hv,fun p => p rfl⟩)

theorem p4free_wqo (s : Nat → Graph) (h : ∀ i, ¬ P4 (s i).V (s i).E) :
    ∃ i j, i < j ∧ Nonempty (Emb (s i) (s j)) :=
  cograph_wqo s (fun i => p4free_co (h i))

theorem p4free_EP {C : Graph → Prop} (hc : Hered C)
    (h : ∀ G, C G → ¬ P4 G.V G.E) : EP C :=
  cograph_EP hc (fun G t => p4free_co (h G t))
end SC.Width
