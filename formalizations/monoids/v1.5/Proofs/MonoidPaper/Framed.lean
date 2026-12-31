import MonoidPaper.Fibers
namespace Mono
set_option autoImplicit false
universe u
variable {A B : Type u} {r : List A} {p v : List (Delta r)}
variable {f : B → Delta r} {x y : List B}

theorem square_proj (e : Frame r) {z : Lin (Block r)} (h : BlockSquare p v z) :
    Square p v (z.bind (proj e)) := by
  induction h with
  | zero => exact .zero
  | product i ha hb =>
    by_cases k : i = e
    · apply Square.eqv (.product ha hb)
      intro g _
      simp [eval_bind,eval_rect,proj,k,Lin.eval]
    · apply Square.eqv .zero
      intro g _
      simp [eval_bind,eval_rect,proj,k,Lin.eval]
  | neg _ ih => exact .neg ih
  | add _ _ ih ih' => exact .add ih ih'
  | eqv _ g ih =>
    apply Square.eqv ih
    intro k _
    rw [eval_bind,eval_bind]
    exact g _ (by intro i j m; rw [m])

theorem square_insert (e : Frame r) {z : Lin (List (Delta r))} (h : Square p v z) :
    BlockSquare p v (z.bind (atFrame e)) := by
  induction h with
  | zero => exact .zero
  | product ha hb => exact .product e ha hb
  | neg _ ih => exact .neg ih
  | add _ _ ih ih' => exact .add ih ih'
  | eqv _ g ih =>
    apply BlockSquare.eqv ih
    intro k _
    rw [eval_bind,eval_bind]
    exact g _ (by intro i j m; rw [m])

theorem block_square_iff (z : Lin (Block r)) :
    BlockSquare p v z ↔ ∀ e : Frame r, Square p v (z.bind (proj e)) :=
  ⟨fun h e => square_proj e h,
   fun h => sum_fibers (BlockSquare p v) .zero (fun _ _ => .add)
      (fun _ _ => .eqv) z (fun e => square_insert e (h e))⟩

theorem framed_zero_iff (z : Lin (Frame r × ExtBasis f B)) :
    EqLin (FrameRel f x y) z .zero ↔ ∀ e : Frame r,
      EqLin (ExtRel f x y) (z.bind (proj e)) .zero := by
  constructor
  · intro h e g hg
    rw [eval_bind]
    exact h _ (proj_respects e g hg)
  · intro h
    let P := fun u => EqLin (FrameRel f x y) u .zero
    have zero : P .zero := fun _ _ => rfl
    have add : ∀ a b, P a → P b → P (.add a b) := by
      intro a b ha hb g hg
      simp only [Lin.eval,ha g hg,hb g hg,Int.add_zero]
    have eqv : ∀ a b, P a → EqLin Eq a b → P b := by
      intro a b ha hb g hg
      rw [← hb g (by intro i j k; rw [k]),ha g hg]
    apply sum_fibers P zero add eqv z
    intro e g hg
    rw [eval_bind]
    exact h e _ (fun i j k => hg (e,i) (e,j) ⟨rfl,k⟩)

theorem frame_kernel (inj : OneToOne f) (x y : List B) (c : Lin (Indexed r f)) :
    BlockSquare (x.map f) (y.map f) (c.bind (represented f x y)) ↔
      EqLin (FrameRel f x y) (c.bind (frameFace f x y)) .zero := by
  rw [block_square_iff,framed_zero_iff]
  apply forall_congr'
  intro e
  have p := proj_map e (lifted f x y) c
  have q := proj_map e (extFace f x y) c
  constructor
  · intro h g hg
    apply (q g (by intro i j k; rw [k])).trans
    exact (base_kernel inj x y (c.bind (proj e))).mp (.eqv h p) g hg
  · intro h
    apply Square.eqv _ (fun g hg => (p g hg).symm)
    apply (base_kernel inj x y (c.bind (proj e))).mpr
    intro g hg
    rw [← q g (by intro i j k; rw [k])]
    exact h g hg

theorem represented_ideal (f : B → Delta r) (x y : List B) (c : Lin (Indexed r f)) :
    BlockIdeal (x.map f) (y.map f) (c.bind (represented f x y)) := by
  intro g hg
  rw [eval_bind,Lin.eval]
  apply eval_zero
  intro a
  unfold represented lifted
  rw [eval_bind]
  have k := generator_ideal (x.map f) (y.map f) (.gen (bigVertex f a.2))
    (fun t => g (a.1,t)) (fun _ _ h => hg _ _ ⟨rfl,h⟩)
  exact k
end Mono
