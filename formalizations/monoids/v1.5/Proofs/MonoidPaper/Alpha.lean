import MonoidPaper.AlphaSpec
import MonoidPaper.Cuts
namespace Mono
set_option autoImplicit false
universe u
variable {A T : Type u} {r x y a b c d : List A}

theorem eval_sub (u v : Lin T) (f : T → Int) :
    (u.sub v).eval f = u.eval f - v.eval f := by
  simp [Lin.sub,Lin.eval,Int.sub_eq_add_neg]

theorem eval_rect (F : List A → List A → T) (f : T → Int) (a c b d : List A) :
    (rect F a c b d).eval f =
      (f (F a b) - f (F a d)) - (f (F c b) - f (F c d)) := by
  simp [rect,eval_sub,Lin.eval]

theorem cut_product (hr : Unbordered r) (common : Common r x y)
    (f : List A × List A → Int) (hf : Respect (PairRel x y) f)
    (ha : Rel x y a c) (hb : Rel x y b d) :
    let k := cut r (fun l q => f (l,q))
    k (a ++ b) - k (a ++ d) = k (c ++ b) - k (c ++ d) := by
  let k := cut r (fun l q => f (l,q))
  change k (a ++ b) - k (a ++ d) = k (c ++ b) - k (c ++ d)
  induction hb with
  | same => omega
  | flip _ ih => omega
  | chain _ _ ih ih' => omega
  | step t s =>
    have hx := common.1.2.1.trans (List.prefix_append x s)
    have hy := common.2.2.1.trans (List.prefix_append y s)
    have rs : Rel x y (x++s) (y++s) := .step [] s
    have front : (fun l q => f (l,q ++ (x ++ s))) =
        (fun l q => f (l,q ++ (y ++ s))) := by
      funext l q
      exact hf _ _ ⟨.same _,rel_product (.same _) rs⟩
    have back : (fun l q => f (a ++ t ++ l,q)) =
        (fun l q => f (c ++ t ++ l,q)) := by
      funext l q
      exact hf _ _ ⟨rel_product (rel_product ha (.same _)) (.same _),.same _⟩
    unfold k
    rw [List.append_assoc t x,List.append_assoc t y,← List.append_assoc a t,
      ← List.append_assoc a t,← List.append_assoc c t,← List.append_assoc c t,
      cut_split (safe_before hr hx),cut_split (safe_before hr hy),
      cut_split (safe_before hr hx),cut_split (safe_before hr hy),front,back]
    omega

theorem cuts_kill_square (hr : Unbordered r) (common : Common r x y)
    (f : List A × List A → Int) (hf : Respect (PairRel x y) f)
    {z : Lin (List A)} (sq : Square x y z) :
    z.eval (cut r (fun l q => f (l,q))) = 0 := by
  induction sq with
  | zero => rfl
  | product ha hb =>
    rw [eval_rect]
    exact Int.sub_eq_zero.mpr (cut_product hr common f hf ha hb)
  | add _ _ p q => simp [Lin.eval,p,q]
  | neg _ p => simp [Lin.eval,p]
  | eqv _ eq p => exact (eq _ (fun _ _ h => congrArg _ h)).symm.trans p

theorem cut_alpha (hr : Unbordered r) (ne : r ≠ [])
    (f : List A × List A → Int) (hf : Respect (PairRel x y) f)
    (z : Box x y r) :
    (alphaGen z).eval (cut r (fun l q => f (l,q))) = (outerGen z).eval f := by
  have front : (fun l q => f (l,q ++ (r ++ z.b))) =
      (fun l q => f (l,q ++ (r ++ z.d))) := by
    funext l q
    exact hf _ _ ⟨.same _,rel_product (.same _) z.right⟩
  have back : (fun l q => f (z.a ++ r ++ l,q)) =
      (fun l q => f (z.c ++ r ++ l,q)) := by
    funext l q
    exact hf _ _ ⟨rel_product z.left (.same _),.same _⟩
  unfold alphaGen outerGen
  rw [eval_rect,eval_rect,cut_separated ne hr,cut_separated ne hr,
    cut_separated ne hr,cut_separated ne hr,front,back]
  omega

theorem alpha_detect (hr : Unbordered r) (common : Common r x y)
    (u : Lin (Box x y r)) (h : Square x y (u.bind alphaGen)) :
    EqLin (PairRel x y) (u.bind outerGen) .zero := by
  intro f hf
  have g := cuts_kill_square hr common f hf h
  rw [eval_bind] at g
  rw [eval_bind,← funext (cut_alpha hr common.1.1 f hf)]
  exact g

theorem alpha_ideal (u : Lin (Box x y r)) :
    EqLin (Rel x y) (u.bind alphaGen) .zero := by
  intro f hf
  rw [eval_bind]
  apply eval_zero
  intro z
  unfold alphaGen
  rw [eval_rect,hf _ _ (rel_product z.left (.same z.b)),
    hf _ _ (rel_product z.left (.same z.d))]
  omega
end Mono

