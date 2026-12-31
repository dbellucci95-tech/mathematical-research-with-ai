import MonoidPaper.ConormalSpec
import MonoidPaper.Normalize
namespace Mono
set_option autoImplicit false
universe u
variable {A T : Type u} {r x y a b c d : List A}

theorem path_split (p l w q : List A) (f : Edge A → Int) :
    (path p (l ++ w) q).eval f =
      (path p l (w ++ q)).eval f + (path (p ++ l) w q).eval f := by
  induction l generalizing p with
  | nil => simp [path,Lin.eval]
  | cons a l ih => simp [path,Lin.eval,ih,Int.add_assoc]

theorem path_invariant (f : Edge A → Int) (hf : Respect (BasisRel x y) f)
    (ha : Rel x y a c) (hb : Rel x y b d) (w : List A) :
    (path a w b).eval f = (path c w d).eval f := by
  induction w generalizing a c with
  | nil => rfl
  | cons u w ih =>
    rw [path,path,Lin.eval,Lin.eval,
      hf (a,u,w++b) (c,u,w++d) ⟨ha,rfl,rel_product (.same _) hb⟩,
      ih (rel_product ha (.same [u]))]
    rfl

theorem path_equivariant (f : Edge A → Int) (s t a w b : List A) :
    (path (s ++ a) w (b ++ t)).eval f =
      (path a w b).eval (fun z => f (act s t z)) := by
  induction w generalizing a with
  | nil => rfl
  | cons u w ih =>
    rw [path,path,Lin.eval,Lin.eval,List.append_assoc s a,ih]
    simp [act,Lin.eval]

theorem deriv_split (u v : List A) (f : Edge A → Int) :
    (deriv (u ++ v)).eval f =
      (path [] u v).eval f + (path u v []).eval f := by
  simp [deriv,path_split]

theorem deriv_context (f : Edge A → Int) (hf : Respect (BasisRel x y) f)
    (h : Rel x y a b) (l t : List A) :
    (deriv (l ++ a ++ t)).eval f - (deriv (l ++ b ++ t)).eval f =
     (path l a t).eval f - (path l b t).eval f := by
  rw [deriv_split,deriv_split,
      path_invariant f hf (rel_product (.same l) h) (.same []) t,
      path_split,path_split,
      path_invariant f hf (.same []) (rel_product h (.same t)) l]
  simp only [List.nil_append]
  omega

theorem deriv_square (f : Edge A → Int) (hf : Respect (BasisRel x y) f)
    {z : Lin (List A)} (sq : Square x y z) :
    z.eval (fun w => (deriv w).eval f) = 0 := by
  induction sq with
  | zero => rfl
  | @product a c b d ha hb =>
    rw [eval_rect,deriv_split,deriv_split,deriv_split,deriv_split,
        path_invariant f hf (.same []) hb a,path_invariant f hf (.same []) hb c,
        path_invariant f hf ha (.same []) b,path_invariant f hf ha (.same []) d]
    omega
  | add _ _ p q => simp [Lin.eval,p,q]
  | neg _ p => simp [Lin.eval,p]
  | eqv _ eq p => exact (eq _ (fun _ _ h => congrArg _ h)).symm.trans p

theorem ideal_cycle {z : Lin (List A)} (h : Ideal x y z) :
    EqLin (BasisRel x y) ((z.bind deriv).bind delta) .zero := by
  intro f hf
  let g : List A → Int := fun w => f (w,PUnit.unit,[]) - f ([],PUnit.unit,w)
  have hg : Respect (Rel x y) g := by
    intro i j k
    unfold g
    rw [hf (i,PUnit.unit,[]) (j,PUnit.unit,[]) ⟨k,rfl,.same _⟩,
        hf ([],PUnit.unit,i) ([],PUnit.unit,j) ⟨.same _,rfl,k⟩]
  rw [eval_bind,eval_bind]
  simp only [deriv,path_telescope,List.nil_append,List.append_nil]
  exact h g hg

theorem eq_bind_eval {B : Type u} {R : B → B → Prop} (z : Lin T) (F G : T → Lin B)
    (h : ∀ t, EqLin R (F t) (G t)) : EqLin R (z.bind F) (z.bind G) := by
  intro f hf
  rw [eval_bind,eval_bind,funext (fun t => h t f hf)]

theorem eval_equiv (f g : T → Int) (z : Lin T) (h : ∀ t, f t = g t) :
    z.eval f = z.eval g := by rw [funext h]

theorem delta_respects (f : Vert A → Int) (hf : Respect (BasisRel x y) f) :
    Respect (BasisRel x y) (fun e => (delta e).eval f) := by
  rintro ⟨l,i,r⟩ ⟨s,j,t⟩ ⟨hl,eq,hr⟩
  change i = j at eq
  subst j
  simp only [delta,Lin.eval]
  rw [hf (l++[i],PUnit.unit,r) (s++[i],PUnit.unit,t)
        ⟨rel_product hl (.same _),rfl,hr⟩,
      hf (l,PUnit.unit,i::r) (s,PUnit.unit,i::t)
        ⟨hl,rfl,rel_product (.same [i]) hr⟩]

theorem aug_map (x y : List A) : AugMap x y aug := by
  constructor
  · intro a b h f hf
    exact hf _ _ (rel_product h.1 h.2.2)
  · intro s t a f _
    simp [act,aug,Lin.eval,Lin.bind]

theorem delta_map (x y : List A) : BiMap x y delta := by
  constructor
  · intro a b h f hf
    exact delta_respects f hf a b h
  · intro s t a f _
    simp [act,action,delta,Lin.eval,Lin.bind]

theorem face_map (x y : List A) : BiMap x y (face x y) := by
  constructor
  · intro a b h f hf
    unfold face
    rw [eval_sub,eval_sub,path_invariant f hf h.1 h.2.2 x,path_invariant f hf h.1 h.2.2 y]
  · intro s t a f _
    unfold face action
    rw [eval_bind,eval_sub,eval_sub]
    simp only [act,path_equivariant f s t]
    rfl

theorem generator_derivative (x y : List A) (z : Lin (Vert A)) :
    EqLin (BasisRel x y) ((z.bind (generator x y)).bind deriv) (z.bind (face x y)) := by
  intro f hf
  rw [eval_bind,eval_bind,eval_bind]
  apply eval_equiv
  intro v
  unfold generator face
  rw [eval_sub,eval_sub,Lin.eval,Lin.eval]
  exact deriv_context f hf (by simpa using Rel.step (x:=x) (y:=y) [] []) _ _

theorem generator_ideal (x y : List A) (z : Lin (Vert A)) :
    Ideal x y (z.bind (generator x y)) := by
  intro f hf
  rw [eval_bind,Lin.eval]
  apply eval_zero
  intro v
  unfold generator
  rw [eval_sub,Lin.eval,Lin.eval,hf _ _ (.step _ _)]
  omega
end Mono
