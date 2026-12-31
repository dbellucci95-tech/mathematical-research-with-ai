import MonoidPaper.BaseChangeSpec
namespace Mono
set_option autoImplicit false
universe u
variable {B D T : Type u} {f : B → D} {x y : List B}

theorem bigVertex_rel (inj : OneToOne f) (a b : ExtBasis f PUnit) :
    BasisRel (x.map f) (y.map f) (bigVertex f a) (bigVertex f b) ↔ ExtRel f x y a b := by
  simp only [bigVertex,BasisRel,ExtRel,
    back_iff inj a.1.1.property b.1.1.property,front_iff inj a.1.2.property b.1.2.property]
  exact ⟨fun h => ⟨h.1.1,h.2.2.2,h.1.2,True.intro,h.2.2.1⟩,
    fun h => ⟨⟨h.1,h.2.2.1⟩,True.intro,h.2.2.2.2,h.2.1⟩⟩

theorem bigEdge_rel (inj : OneToOne f) (a b : ExtBasis f B) :
    BasisRel (x.map f) (y.map f) (bigEdge f a) (bigEdge f b) ↔ ExtRel f x y a b := by
  simp only [bigEdge,BasisRel,ExtRel,
    back_iff inj a.1.1.property b.1.1.property,front_iff inj a.1.2.property b.1.2.property]
  exact ⟨fun h => ⟨h.1.1,h.2.2.2,h.1.2,inj _ _ h.2.1,h.2.2.1⟩,
    fun h => ⟨⟨h.1,h.2.2.1⟩,congrArg f h.2.2.2.1,h.2.2.2.2,h.2.1⟩⟩

theorem bigVertex_surj (f : B → D) (v : Vert D) : ∃ a, bigVertex f a = v := by
  rcases v with ⟨l,⟨⟩,r⟩
  obtain ⟨a,s,hs,k⟩ := front_exists f l.reverse
  obtain ⟨b,t,ht,g⟩ := front_exists f r
  have h := congrArg List.reverse k
  simp only [List.reverse_reverse,List.reverse_append,← List.map_reverse] at h
  refine ⟨((⟨s.reverse,by simpa⟩,⟨t,ht⟩),(a.reverse,PUnit.unit,b)),?_⟩
  simp only [bigVertex,← h,← g]

theorem path_extension (e : Outer f) (a w b : List B) (g : Edge D → Int) :
    (path (e.1.val ++ a.map f) (w.map f) (b.map f ++ e.2.val)).eval g =
    (path a w b).eval (fun t => g (bigEdge f (e,t))) := by
  induction w generalizing a with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons,path,Lin.eval]
    have eq : e.1.val ++ a.map f ++ [f i] = e.1.val ++ (a ++ [i]).map f := by simp
    rw [eq,ih]
    simp [bigEdge]

theorem face_extension (f : B → D) (x y : List B) (a : ExtBasis f PUnit) (g : Edge D → Int) :
    (face (x.map f) (y.map f) (bigVertex f a)).eval g =
    (extFace f x y a).eval (fun t => g (bigEdge f t)) := by
  unfold face extFace
  rw [eval_bind,face,eval_sub,eval_sub]
  simp only [bigVertex,path_extension a.1,Lin.eval]

theorem basis_symm {T : Type u} {a b : Basis B T} (h : BasisRel x y a b) :
    BasisRel x y b a := ⟨.flip h.1,h.2.1.symm,.flip h.2.2⟩

theorem basis_trans {T : Type u} {a b c : Basis B T} (h : BasisRel x y a b)
    (k : BasisRel x y b c) : BasisRel x y a c :=
  ⟨.chain h.1 k.1,h.2.1.trans k.2.1,.chain h.2.2 k.2.2⟩

theorem test_extension (inj : OneToOne f) (g : ExtBasis f B → Int)
    (hg : Respect (ExtRel f x y) g) :
    ∃ k : Edge D → Int, Respect (BasisRel (x.map f) (y.map f)) k ∧
      ∀ a, k (bigEdge f a) = g a := by
  classical
  let R := BasisRel (B:=D) (x.map f) (y.map f)
  let hit := fun t => ∃ a, R (bigEdge f a) t
  let k := fun t => if h : hit t then g (Classical.choose h) else 0
  have aux {a t} (ha : R (bigEdge f a) t) : k t = g a := by
    have h : hit t := ⟨a,ha⟩
    unfold k
    rw [dif_pos h]
    exact hg _ _ ((bigEdge_rel inj _ _).mp
      (basis_trans (Classical.choose_spec h) (basis_symm ha)))
  refine ⟨k,?_,fun a => aux ⟨.same _,rfl,.same _⟩⟩
  intro i j h
  by_cases u : hit i
  · obtain ⟨a,ha⟩ := u
    exact (aux ha).trans (aux (basis_trans ha h)).symm
  · have v : ¬hit j := fun ⟨a,k⟩ => u ⟨a,basis_trans k (basis_symm h)⟩
    simp [k,u,v]

theorem base_kernel (inj : OneToOne f) (x y : List B) (c : Lin (ExtBasis f PUnit)) :
    Square (x.map f) (y.map f) (c.bind (fun a =>
      generator (x.map f) (y.map f) (bigVertex f a))) ↔
    EqLin (ExtRel f x y) (c.bind (extFace f x y)) .zero := by
  let d := c.bind (fun a => Lin.gen (bigVertex f a))
  have k : EqLin Eq (d.bind (generator (x.map f) (y.map f)))
      (c.bind (fun a => generator (x.map f) (y.map f) (bigVertex f a))) := by
    intro g _
    unfold d
    rw [eval_bind,eval_bind,eval_bind]
    rfl
  have eq (g : Edge D → Int) :
      (d.bind (face (x.map f) (y.map f))).eval g =
      (c.bind (extFace f x y)).eval (fun t => g (bigEdge f t)) := by
    unfold d
    rw [eval_bind,eval_bind,eval_bind]
    simp only [Lin.eval,face_extension]
  constructor
  · intro sq g hg
    obtain ⟨t,ht,r⟩ := test_extension inj g hg
    have h := (face_kernel (x.map f) (y.map f) d).mpr
      (Square.eqv sq (fun z hz => (k z hz).symm)) t ht
    rw [eq,funext r] at h
    exact h
  · intro h
    apply Square.eqv _ k
    apply (face_kernel _ _ _).mp
    intro g hg
    rw [eq]
    exact h _ (fun i j r => hg _ _ ((bigEdge_rel inj i j).mpr r))

theorem base_change (inj : OneToOne f) (x y : List B) : BaseChangeSpec f x y :=
  ⟨bigVertex_rel inj,bigEdge_rel inj,bigVertex_surj f,base_kernel inj x y⟩

theorem used_base_change {A : Type u} {r : List A} (p v : List (Delta r)) :
    BaseChangeSpec (fun t : Used p v => t.val) (first p v) (second p v) ∧
    (first p v).map Subtype.val = p ∧ (second p v).map Subtype.val = v := by
  refine ⟨base_change (fun _ _ h => Subtype.ext h) _ _,?_,?_⟩ <;>
    simp only [first,second,List.attachWith_map_subtype_val]
end Mono
