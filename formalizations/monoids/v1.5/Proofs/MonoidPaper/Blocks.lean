import MonoidPaper.ComparisonSpec
import MonoidPaper.Prefix
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u} {r : List A} {p v : List (Delta r)}
abbrev orig {A : Type u} {r : List A} (p : List (Delta r)) := r ++ expand p

theorem pack_injective {z w : Block r} (eq : pack z = pack w) : z = w := by
  obtain ⟨hl,hq,hp⟩ := coordinates_unique z.1.1.property w.1.1.property
    z.1.2.property w.1.2.property eq
  exact Prod.ext (Prod.ext (Subtype.ext hl) (Subtype.ext hq)) hp

theorem decode_pack (z : Block r) : decodeBlock (r:=r) (pack z) = .gen z := by
  have h : ∃ w : Block r, pack w = pack z := ⟨z,rfl⟩
  rw [decodeBlock,dif_pos h,pack_injective (Classical.choose_spec h)]

theorem eval_decoded (z : Block r) (f : Block r → Int) :
    (decodeBlock (pack z)).eval f = f z := by rw [decode_pack,Lin.eval]

theorem pack_rel {z w : Block r} (h : BlockRel p v z w) :
    Rel (orig p) (orig v) (pack z) (pack w) := by
  unfold pack
  rw [h.1]
  exact lift_relation h.2 _ _

theorem orig_decompose {a b : List A} (h : Rel (orig p) (orig v) a b) :
    a = b ∨ ∃ e : Frame r, ∃ t s : List (Delta r),
      a = pack (e,t) ∧ b = pack (e,s) ∧ Rel p v t s := by
  rcases descend_relation h with eq|⟨l,q,i,k,t,s,f,g,c⟩
  · exact .inl eq
  · exact .inr ⟨(⟨l,i⟩,⟨q,k⟩),t,s,f,g,c⟩

theorem decode_ideal {z : Lin (List A)} (h : Ideal (orig p) (orig v) z) :
    BlockIdeal p v (z.bind decodeBlock) := by
  intro f hf
  rw [eval_bind]
  apply h
  intro a b g
  rcases orig_decompose g with rfl|⟨e,t,s,rfl,rfl,c⟩
  · rfl
  · simpa only [eval_decoded] using hf (e,t) (e,s) ⟨rfl,c⟩

theorem decode_surj {z : Lin (Block r)} (h : BlockIdeal p v z) :
    ∃ w, Ideal (orig p) (orig v) w ∧ EqLin Eq (w.bind decodeBlock) z := by
  refine ⟨z.bind encodeBlock,?_,?_⟩
  · intro f hf
    rw [eval_bind]
    exact h _ (fun _ _ g => hf _ _ (pack_rel g))
  · intro f _
    rw [eval_bind,eval_bind]
    simp only [encodeBlock,Lin.eval,eval_decoded]

theorem encode_decode_ideal {z : Lin (List A)} (h : Ideal (orig p) (orig v) z) :
    EqLin Eq ((z.bind (decodeBlock (r:=r))).bind encodeBlock) z := by
  intro f _
  let g := fun w : List A => (decodeBlock (r:=r) w).eval (fun t => (encodeBlock t).eval f)
  have k : Respect (Rel (orig p) (orig v)) (fun w => g w - f w) := by
    intro a b u
    rcases orig_decompose u with rfl|⟨e,t,s,rfl,rfl,_⟩
    · rfl
    · simp [g,eval_decoded,encodeBlock,Lin.eval]
  have z0 := h _ k
  rw [eval_diff,Lin.eval] at z0
  rw [eval_bind,eval_bind]
  exact Int.sub_eq_zero.mp z0

def merge (e g : Frame r) : Frame r := (e.1,g.2)

theorem pack_product (e g : Frame r) (m : List (Delta r))
    (hm : expand m = e.2.val ++ g.1.val ++ r) (t s : List (Delta r)) :
    pack (e,t) ++ pack (g,s) = pack (merge e g,t ++ m ++ s) := by
  simp [pack,merge,inContext,expand_append,hm,List.append_assoc]

theorem decode_product {a b c d : List A}
    (ha : Rel (orig p) (orig v) a c) (hb : Rel (orig p) (orig v) b d) :
    BlockSquare p v ((rect (· ++ ·) a c b d).bind decodeBlock) := by
  rcases orig_decompose ha with rfl|⟨e,t,u,rfl,rfl,ac⟩
  · apply BlockSquare.eqv .zero
    intro f _
    simp [eval_bind,eval_rect,Lin.eval]
  rcases orig_decompose hb with rfl|⟨g,s,w,rfl,rfl,bd⟩
  · apply BlockSquare.eqv .zero
    intro f _
    simp [eval_bind,eval_rect,Lin.eval]
  obtain ⟨m,hm⟩ := expand_exists (suffix_long_return r (e.2.val ++ g.1.val))
  apply BlockSquare.eqv (.product (merge e g) (rel_product ac (.same m)) bd)
  intro f _
  rw [eval_bind,eval_rect,eval_rect]
  simp only [pack_product e g m hm,eval_decoded]

theorem decode_square {z : Lin (List A)} (sq : Square (orig p) (orig v) z) :
    BlockSquare p v (z.bind decodeBlock) := by
  induction sq with
  | zero => exact .zero
  | product ha hb => exact decode_product ha hb
  | neg _ ih => exact .neg ih
  | add _ _ ih ih' => exact .add ih ih'
  | eqv _ h ih =>
    apply BlockSquare.eqv ih
    intro f _
    rw [eval_bind,eval_bind]
    exact h _ (by intro i j k; rw [k])
end Mono
