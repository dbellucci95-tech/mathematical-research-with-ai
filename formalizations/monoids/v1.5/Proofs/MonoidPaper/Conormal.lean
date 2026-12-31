import MonoidPaper.Derivative
/-! An explicit inverse on cycles, using a representative in each word class.
    The identities are integral and work for infinite alphabets. -/
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u} {r x y a b c d : List A}

noncomputable def retr (x y : List A) (e : Edge A) : Lin (List A) :=
  Lin.sub (.gen (canon x y e.1 ++ [e.2.1] ++ canon x y e.2.2))
    (.gen (canon x y (e.1 ++ [e.2.1]) ++ canon x y e.2.2))

theorem retr_constant (f : List A → Int) :
    Respect (BasisRel x y) (fun e => (retr x y e).eval f) := by
  rintro ⟨l,i,r⟩ ⟨s,j,t⟩ ⟨hl,eq,hr⟩
  change i = j at eq
  subst j
  change Rel x y l s at hl
  change Rel x y r t at hr
  simp only [retr]
  rw [canon_eq hl,canon_eq hr,canon_eq (rel_product hl (.same [i]))]

theorem bridge (x y p : List A) (i : A) :
    Rel x y (canon x y p ++ [i]) (canon x y (p ++ [i])) :=
  .chain (rel_product (.flip (canon_rel x y p)) (.same _)) (canon_rel _ _ _)

theorem retr_ideal (x y : List A) (u : Lin (Edge A)) :
    Ideal x y (u.bind (retr x y)) := by
  intro f hf
  rw [eval_bind,Lin.eval]
  apply eval_zero
  intro e
  unfold retr
  rw [eval_sub,Lin.eval,Lin.eval,hf _ _ (rel_product (bridge _ _ _ _) (.same _))]
  omega

noncomputable def pot (x y : List A) (f : Edge A → Int) (v : Vert A) : Int :=
  (path [] (canon x y v.1) v.2.2).eval f

theorem pot_constant (f : Edge A → Int) (hf : Respect (BasisRel x y) f) :
    Respect (BasisRel x y) (pot x y f) := by
  intro v w h
  unfold pot
  rw [canon_eq h.1]
  exact path_invariant f hf (.same _) h.2.2 _

theorem retr_deriv (f : Edge A → Int) (hf : Respect (BasisRel x y) f) (e : Edge A) :
    (retr x y e).eval (fun w => (deriv w).eval f) =
      f e - (delta e).eval (pot x y f) := by
  rcases e with ⟨l,i,r⟩
  have b := bridge x y l i
  have eq := deriv_context f hf b [] (canon x y r)
  simp only [List.nil_append] at eq
  unfold retr
  rw [eval_sub,Lin.eval,Lin.eval,eq,path_step]
  have g : Rel x y (i :: canon x y r) (i :: r) := rel_product (.same [i]) (.flip (canon_rel x y r))
  rw [path_invariant f hf (.same []) g (canon x y l),
      path_invariant f hf (.same []) (.flip (canon_rel x y r)) (canon x y (l ++ [i])),
      hf ([] ++ canon x y l,i,canon x y r) (l,i,r) ⟨.flip (canon_rel _ _ _),rfl,.flip (canon_rel _ _ _)⟩]
  simp only [delta,Lin.eval,pot,List.singleton_append]
  omega

theorem cycle_lift {u : Lin (Edge A)} (h : EqLin (BasisRel x y) (u.bind delta) .zero) :
    EqLin (BasisRel x y) ((u.bind (retr x y)).bind deriv) u := by
  intro f hf
  have k := h _ (pot_constant f hf)
  rw [eval_bind,Lin.eval] at k
  rw [eval_bind,eval_bind,funext (retr_deriv f hf),eval_diff,k,Int.sub_zero]

theorem retr_path (x y l p : List A) :
    Square x y (((path p l []).bind (retr x y)).sub
      (Lin.sub (.gen (canon x y p ++ l)) (.gen (canon x y (p ++ l))))) := by
  induction l generalizing p with
  | nil =>
    apply Square.eqv .zero
    intro f _
    simp [path,Lin.bind,eval_sub,Lin.eval]
  | cons i l ih =>
    have step := Square.product (bridge x y p i) (.flip (canon_rel x y l))
    apply Square.eqv (.add step (ih (p ++ [i])))
    intro f _
    simp only [path,Lin.bind,Lin.eval,eval_sub,eval_rect,retr,List.append_nil,
      List.append_assoc,List.singleton_append]
    omega

noncomputable def remWord (x y w : List A) : Lin (List A) :=
  Lin.sub (.gen (canon x y [] ++ w)) (.gen (canon x y w))

theorem rem_identity {z : Lin (List A)} (h : Ideal x y z) :
    Square x y ((z.bind (remWord x y)).sub z) := by
  let F := fun w => rect (· ++ ·) (canon x y []) [] w (canon x y w)
  have g : Square x y (z.bind F) := by
    clear h
    induction z with
    | zero => exact .zero
    | add _ _ p q => exact .add p q
    | neg _ p => exact .neg p
    | gen w => exact .product (.flip (canon_rel x y [])) (canon_rel x y w)
  apply Square.eqv g
  intro f _
  let N := canon x y
  have p := h (fun w => f (N [] ++ N w)) (by
    intro i j k
    simp only [N,canon_eq k])
  have q := h (fun w => f (N w)) (by
    intro i j k
    simp only [N,canon_eq k])
  simp only [N,Lin.eval] at p q
  rw [eval_bind,eval_sub,eval_bind]
  simp only [F,remWord,eval_rect,eval_sub,Lin.eval,List.nil_append,eval_diff,p,q]
  omega

theorem deriv_recover {z : Lin (List A)} (h : Ideal x y z) :
    Square x y (((z.bind deriv).bind (retr x y)).sub z) := by
  have p := square_linear (F:=fun w => (deriv w).bind (retr x y))
    (G:=remWord x y) z (fun w => retr_path x y w [])
  apply Square.eqv (.add p (rem_identity h))
  intro f _
  simp only [Lin.eval,eval_sub,eval_bind]
  omega

theorem conormal_injection {z : Lin (List A)} (h : Ideal x y z) :
    Square x y z ↔ EqLin (BasisRel x y) (z.bind deriv) .zero := by
  constructor
  · intro sq f hf
    rw [eval_bind]
    exact deriv_square f hf sq
  · intro dead
    apply Square.eqv (.neg (deriv_recover h))
    intro f _
    have g := dead _ (retr_constant f)
    rw [Lin.eval] at g
    rw [Lin.eval,eval_sub,eval_bind,g]
    omega

theorem conormal_exact (x y : List A) : ConormalSpec x y := by
  refine ⟨fun _ h => conormal_injection h,?_⟩
  intro c
  constructor
  · intro k
    exact ⟨_,retr_ideal x y c,cycle_lift k⟩
  · rintro ⟨z,h,k⟩ f hf
    have g := ideal_cycle h f hf
    rw [eval_bind,k _ (delta_respects f hf)] at g
    rw [eval_bind]
    exact g
end Mono
