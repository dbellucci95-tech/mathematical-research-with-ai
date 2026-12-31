import MonoidPaper.Blocks
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u} {r : List A} {p v : List (Delta r)}

theorem lift_product (e : Frame r) {a c b d : List (Delta r)}
    (ha : Rel p v a c) (hb : Rel p v b d) :
    ∃ z : Box (orig p) (orig v) r, EqLin Eq
      ((rect (fun s t => (e,s ++ t)) a c b d).bind encodeBlock) (alphaGen z) := by
  obtain ⟨l,hl⟩ := expanded_returns a
  obtain ⟨k,hk⟩ := expanded_returns c
  have left : Rel (orig p) (orig v) (e.1.val ++ l ++ r) (e.1.val ++ k ++ r) := by
    have g := lift_relation ha e.1.val []
    simpa [inContext,List.append_assoc,hl,hk] using g
  have right : Rel (orig p) (orig v) (r ++ (expand b ++ e.2.val)) (r ++ (expand d ++ e.2.val)) := by
    simpa [inContext] using lift_relation hb [] e.2.val
  refine ⟨⟨_,_,_,_,left,right⟩,?_⟩
  intro f _
  rw [eval_bind,eval_rect,alphaGen,eval_rect]
  simp only [encodeBlock,Lin.eval,pack,inContext,expand_append]
  rw [List.append_assoc e.1.val l r,List.append_assoc e.1.val k r,hl,hk]
  simp [List.append_assoc]

theorem lift_square {z : Lin (Block r)} (sq : BlockSquare p v z) :
    ∃ u : Lin (Box (orig p) (orig v) r), EqLin Eq (z.bind encodeBlock) (u.bind alphaGen) := by
  induction sq with
  | zero => exact ⟨.zero,fun _ _ => rfl⟩
  | product e ha hb =>
    obtain ⟨z,hz⟩ := lift_product e ha hb
    exact ⟨.gen z,hz⟩
  | neg _ ih =>
    obtain ⟨u,h⟩ := ih
    exact ⟨.neg u,fun f hf => congrArg Neg.neg (h f hf)⟩
  | add _ _ ih ih' =>
    obtain ⟨u,h⟩ := ih
    obtain ⟨w,g⟩ := ih'
    exact ⟨.add u w,by intro f hf; simp only [Lin.bind,Lin.eval,h f hf,g f hf]⟩
  | eqv _ h ih =>
    obtain ⟨u,g⟩ := ih
    refine ⟨u,?_⟩
    intro f hf
    rw [← g f hf,eval_bind,eval_bind]
    exact (h _ (by intro i j k; rw [k])).symm

theorem initial_nil (r : List A) : Initial r [] := by
  intro a h
  have := h.length_le
  simp at this
  exact List.length_eq_zero_iff.mp (by omega)

theorem terminal_nil (r : List A) : Terminal r [] := by
  intro t _ ht
  simpa using ht

theorem left_coordinates {a c : List A} (h : Rel (orig p) (orig v) (a ++ r) (c ++ r)) :
    ∃ l, Initial r l ∧ ∃ t u : List (Delta r),
      a ++ r = l ++ r ++ expand t ∧ c ++ r = l ++ r ++ expand u ∧ Rel p v t u := by
  obtain ⟨l,i,t,e⟩ := initial_split r a
  obtain ⟨k,j,u,g⟩ := initial_split r c
  have z : Rel (orig p) (orig v) (inContext l r [] t) (inContext k r [] u) := by
    simpa only [inContext,List.append_nil,← e,← g] using h
  obtain ⟨rfl,_,s⟩ := (presentation_coordinates i j (terminal_nil _) (terminal_nil _)).mp z
  exact ⟨l,i,t,u,e,g,s⟩

theorem right_coordinates {b d : List A} (h : Rel (orig p) (orig v) (r ++ b) (r ++ d)) :
    ∃ q, Terminal r q ∧ ∃ t u : List (Delta r),
      b = expand t ++ q ∧ d = expand u ++ q ∧ Rel p v t u := by
  obtain ⟨q,i,t,e⟩ := terminal_split r b
  obtain ⟨k,j,u,g⟩ := terminal_split r d
  have z : Rel (orig p) (orig v) (inContext [] r q t) (inContext [] r k u) := by
    simpa only [inContext,List.nil_append,List.append_assoc,← e,← g] using h
  obtain ⟨_,rfl,s⟩ := (presentation_coordinates (initial_nil _) (initial_nil _) i j).mp z
  exact ⟨q,i,t,u,e,g,s⟩

theorem decode_alpha_gen (z : Box (orig p) (orig v) r) :
    BlockSquare p v ((alphaGen z).bind decodeBlock) := by
  obtain ⟨l,i,a,c,ha,hc,ac⟩ := left_coordinates z.left
  obtain ⟨q,j,b,d,hb,hd,bd⟩ := right_coordinates z.right
  let e : Frame r := (⟨l,i⟩,⟨q,j⟩)
  apply BlockSquare.eqv (.product e ac bd)
  intro f _
  have g (t u : List (Delta r)) :
      (decodeBlock (l ++ r ++ expand t ++ (expand u ++ q))).eval f = f (e,t++u) := by
    have eq : l ++ r ++ expand t ++ (expand u ++ q) = pack (e,t++u) := by
      simp [pack,e,inContext,expand_append,List.append_assoc]
    rw [eq,eval_decoded]
  rw [eval_bind,alphaGen,eval_rect,eval_rect,ha,hc,hb,hd,g,g,g,g]

theorem decode_alpha (u : Lin (Box (orig p) (orig v) r)) :
    BlockSquare p v ((u.bind alphaGen).bind decodeBlock) := by
  induction u with
  | zero => exact .zero
  | gen z => exact decode_alpha_gen z
  | add _ _ ih ih' => exact .add ih ih'
  | neg _ ih => exact .neg ih

theorem decode_kernel {z : Lin (List A)} (h : Ideal (orig p) (orig v) z) :
    BlockSquare p v (z.bind decodeBlock) ↔
    ∃ u : Lin (Box (orig p) (orig v) r), Square (orig p) (orig v) (z.sub (u.bind alphaGen)) := by
  constructor
  · intro sq
    obtain ⟨u,g⟩ := lift_square sq
    refine ⟨u,Square.eqv .zero ?_⟩
    intro f hf
    rw [eval_sub,← g f hf,encode_decode_ideal h f hf,Lin.eval,Int.sub_self]
  · rintro ⟨u,g⟩
    apply BlockSquare.eqv (.add (decode_square g) (decode_alpha u))
    intro f _
    simp only [Lin.eval,eval_bind,eval_sub]
    omega

theorem comparison (hr : Unbordered r) (h : Common r (orig p) (orig v)) :
    ComparisonSpec (orig p) (orig v) r p v :=
  ⟨alpha_exact hr h,fun _ g => decode_ideal g,fun _ g => decode_square g,
    fun _ g => decode_surj g,fun _ g => decode_kernel g⟩

theorem shortest_comparison {x y : List A} (enc : Encodes x y r p v) :
    ComparisonSpec x y r p v := by
  obtain ⟨sh,u,rfl,rfl⟩ := enc
  exact comparison u sh.1

end Mono
