import MonoidPaper.Alpha
/-! Change of lifts for the injection, via unrestricted normal representatives.
    This uses no decidability or confluence for the presented monoid. -/
namespace Mono
set_option autoImplicit false
universe u
variable {A T : Type u} {r x y a b c d : List A}

def congruence (x y : List A) : Setoid (List A) :=
  ⟨Rel x y,⟨Rel.same,fun h => .flip h,fun h g => .chain h g⟩⟩

noncomputable def canon (x y a : List A) : List A :=
  Classical.choose (Quotient.exists_rep (Quotient.mk (congruence x y) a))

theorem canon_rel (x y a : List A) : Rel x y a (canon x y a) :=
  Rel.flip (Quotient.exact (s:=congruence x y)
    (Classical.choose_spec (Quotient.exists_rep (Quotient.mk (congruence x y) a))))

theorem canon_eq (h : Rel x y a b) : canon x y a = canon x y b := by
  let s := congruence x y
  let pick := fun z : Quotient s => Classical.choose (Quotient.exists_rep z)
  exact congrArg pick (Quotient.sound (s:=s) h)

theorem Square.sub {u v : Lin (List A)} (p : Square x y u) (q : Square x y v) :
    Square x y (u.sub v) := .add p (.neg q)

theorem square_linear {F G : T → Lin (List A)} (z : Lin T)
    (h : ∀ t, Square x y ((F t).sub (G t))) :
    Square x y ((z.bind F).sub (z.bind G)) := by
  induction z with
  | zero => exact .sub .zero .zero
  | gen t => exact h t
  | add _ _ p q =>
    apply Square.eqv (.add p q)
    intro f _
    simp only [Lin.bind,eval_sub,Lin.eval]
    omega
  | neg _ p =>
    apply Square.eqv (.neg p)
    intro f _
    simp only [Lin.bind,eval_sub,Lin.eval]
    omega

noncomputable def normalized (x y r : List A) (z : List A × List A) : Lin (List A) :=
  .gen (canon x y z.1 ++ r ++ canon x y z.2)

theorem change_lift (z : Box x y r) :
    Square x y ((alphaGen z).sub ((outerGen z).bind (normalized x y r))) := by
  let n := canon x y
  have ha := canon_rel x y z.a
  have hc := canon_rel x y z.c
  have hb := canon_rel x y z.b
  have hd := canon_rel x y z.d
  have left : Rel x y (n z.a ++ r) (n z.c ++ r) :=
    .chain (.flip (rel_product ha (.same _))) (.chain z.left (rel_product hc (.same _)))
  have first := Square.sub (Square.product ha z.right) (Square.product hc z.right)
  have last := Square.sub (Square.product left hb) (Square.product left hd)
  apply Square.eqv (.add first last)
  intro f _
  simp only [alphaGen,outerGen,rect,Lin.sub,Lin.bind,Lin.eval,normalized,n,List.append_assoc]
  omega

theorem alpha_descend (u : Lin (Box x y r))
    (h : EqLin (PairRel x y) (u.bind outerGen) .zero) :
    Square x y (u.bind alphaGen) := by
  apply Square.eqv (square_linear u change_lift)
  intro f _
  have g : Respect (PairRel x y) (fun z => (normalized x y r z).eval f) := by
    intro i j k
    simp only [normalized,canon_eq k.1,canon_eq k.2]
  have z := h _ g
  rw [eval_bind,Lin.eval] at z
  rw [eval_sub,eval_bind]
  simp only [eval_bind,z,Int.sub_zero]

theorem alpha_exact (hr : Unbordered r) (common : Common r x y) : AlphaSpec x y r :=
  fun u => ⟨alpha_ideal u,alpha_detect hr common u,alpha_descend u⟩
end Mono
