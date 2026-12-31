import MonoidPaper.Conormal
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u} {r x y a b c d : List A}

theorem contextual_difference (h : Rel x y a b) :
    ∃ z : Lin (Vert A), ∀ f : List A → Int,
      z.eval (fun v => (generator x y v).eval f) = f a - f b := by
  induction h with
  | same a => exact ⟨.zero,by simp [Lin.eval]⟩
  | step l t => exact ⟨.gen (l,PUnit.unit,t),by simp [Lin.eval,generator,eval_sub]⟩
  | flip _ ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨.neg z,by intro f; rw [Lin.eval,hz]; omega⟩
  | chain _ _ ih ih' =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := ih'
    exact ⟨.add z w,by intro f; rw [Lin.eval,hz,hw]; omega⟩

theorem ideal_generated {z : Lin (List A)} (h : Ideal x y z) :
    ∃ c : Lin (Vert A), EqLin Eq (c.bind (generator x y)) z := by
  let G := fun a => Classical.choose (contextual_difference (canon_rel x y a))
  have hg (a : List A) (f : List A → Int) :
      (G a).eval (fun v => (generator x y v).eval f) = f a - f (canon x y a) :=
    Classical.choose_spec (contextual_difference (canon_rel x y a)) f
  refine ⟨z.bind G,?_⟩
  intro f _
  have g := h (fun a => f (canon x y a)) (by intro i j k; exact congrArg f (canon_eq k))
  rw [Lin.eval] at g
  rw [eval_bind,eval_bind,funext (fun a => hg a f),eval_diff,g,Int.sub_zero]

theorem aug_surjective (x y : List A) (v : Lin (List A)) :
    ∃ c, EqLin (Rel x y) (Lin.bind aug c) v := by
  refine ⟨v.bind split,?_⟩
  intro f _
  rw [eval_bind,eval_bind]
  simp [split,Lin.eval,aug]

theorem vertex_exact (x y : List A) (c : Lin (Vert A)) :
    EqLin (Rel x y) (c.bind aug) .zero ↔
      ∃ b, EqLin (BasisRel x y) (Lin.bind delta b) c := by
  constructor
  · intro h
    refine ⟨c.bind sectionPath,?_⟩
    intro f hf
    let g : List A → Int := fun w => f ([],PUnit.unit,w)
    have z := h g (fun _ _ h => hf _ _ ⟨.same _,rfl,h⟩)
    rw [eval_bind,Lin.eval] at z
    rw [eval_bind,eval_bind]
    have eq (a : Vert A) : (sectionPath a).eval (fun e => (delta e).eval f) =
        f a - (aug a).eval g := by
      rcases a with ⟨l,⟨⟩,r⟩
      simp only [sectionPath,path_telescope,List.nil_append,aug,g,Lin.eval]
    simp only [eq]
    rw [eval_diff f (fun a => (aug a).eval g),z,Int.sub_zero]
  · rintro ⟨b,hb⟩ f hf
    have g : Respect (BasisRel x y) (fun v => (aug v).eval f) :=
      fun _ _ h => hf _ _ (rel_product h.1 h.2.2)
    rw [eval_bind,Lin.eval,← hb _ g,eval_bind]
    exact eval_zero _ b (by intro a; simp [delta,Lin.eval,aug]; omega)

theorem edge_exact (x y : List A) (c : Lin (Edge A)) :
    EqLin (BasisRel x y) (Lin.bind delta c) .zero ↔
    ∃ b, EqLin (BasisRel x y) (Lin.bind (face x y) b) c := by
  rw [(conormal_exact x y).2]
  constructor
  · rintro ⟨z,h,k⟩
    obtain ⟨b,q⟩ := ideal_generated h
    refine ⟨b,?_⟩
    intro f hf
    rw [← generator_derivative x y b f hf,← k f hf,eval_bind,eval_bind deriv f z]
    exact q _ (by intro i j h; rw [h])
  · rintro ⟨b,eq⟩
    exact ⟨_,generator_ideal x y b,fun f hf =>
      (generator_derivative x y b f hf).trans (eq f hf)⟩

theorem face_kernel (x y : List A) (c : Lin (Vert A)) :
    EqLin (BasisRel x y) (Lin.bind (face x y) c) .zero ↔
    Square x y (c.bind (generator x y)) := by
  rw [conormal_injection (generator_ideal x y c)]
  exact ⟨fun h f hf => (generator_derivative x y c f hf).trans (h f hf),
    fun h f hf => (generator_derivative x y c f hf).symm.trans (h f hf)⟩

theorem presentation_prefix (x y : List A) : PrefixSpec x y :=
  ⟨aug_map x y,delta_map x y,face_map x y,aug_surjective x y,
    vertex_exact x y,edge_exact x y,face_kernel x y⟩

end Mono
