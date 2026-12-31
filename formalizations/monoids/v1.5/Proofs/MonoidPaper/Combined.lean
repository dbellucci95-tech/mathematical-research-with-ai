import MonoidPaper.Framed
namespace Mono
set_option autoImplicit false
universe u
variable {A B : Type u} {r : List A} {p v : List (Delta r)}
variable {f : B → Delta r} {x y : List B}

theorem frame_represents (e : Frame r) {z : Lin (List (Delta r))}
    (h : Ideal (x.map f) (y.map f) z) :
    ∃ c : Lin (Indexed r f), EqLin Eq (z.bind (atFrame e)) (c.bind (represented f x y)) := by
  obtain ⟨b,hb⟩ := ideal_generated h
  let pre := fun i => Classical.choose (bigVertex_surj f i)
  have he (i : Vert (Delta r)) : bigVertex f (pre i) = i :=
    Classical.choose_spec (bigVertex_surj f i)
  refine ⟨b.bind (fun i => .gen (e,pre i)),?_⟩
  intro g _
  rw [eval_bind,← hb _ (by intro i j k; rw [k])]
  simp only [eval_bind,Lin.eval,represented,lifted,he]
  rfl

theorem block_represents {z : Lin (Block r)} (h : BlockIdeal (x.map f) (y.map f) z) :
    ∃ c : Lin (Indexed r f), EqLin Eq z (c.bind (represented f x y)) := by
  let P := fun t => ∃ c : Lin (Indexed r f), EqLin Eq t (c.bind (represented f x y))
  have zero : P .zero := ⟨.zero,fun _ _ => rfl⟩
  have add : ∀ a b, P a → P b → P (.add a b) := by
    rintro a b ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨.add c d,by intro g hg; simp only [Lin.eval,Lin.bind,hc g hg,hd g hg]⟩
  have eqv : ∀ a b, P a → EqLin Eq a b → P b := by
    rintro a b ⟨c,hc⟩ k
    exact ⟨c,fun g hg => (k g hg).symm.trans (hc g hg)⟩
  apply sum_fibers P zero add eqv z
  intro e
  apply frame_represents
  intro g hg
  rw [eval_bind]
  exact h _ (proj_respects e g hg)

theorem comparison_finite {l q : List A} (enc : Encodes l q r p v) :
    FullComparisonSpec l q r p v := by
  let f := fun t : Used p v => t.val
  let x := first p v
  let y := second p v
  have inj : OneToOne f := fun _ _ h => Subtype.ext h
  obtain ⟨base,hx,hy⟩ := used_base_change p v
  change x.map f = p at hx
  change y.map f = v at hy
  have comp := shortest_comparison enc
  refine ⟨comp,base,?_,?_,?_⟩
  · intro z hz
    apply block_represents (f:=f) (x:=x) (y:=y)
    rw [hx,hy]
    exact comp.2.1 z hz
  · intro c
    apply comp.2.2.2.1
    have g := represented_ideal f x y c
    rw [hx,hy] at g
    exact g
  · intro z hz c hc
    have g := frame_kernel inj x y c
    rw [hx,hy] at g
    rw [← comp.2.2.2.2 z hz]
    exact ⟨fun h => .eqv (g.mpr h) (fun u hu => (hc u hu).symm),
           fun h => g.mp (.eqv h hc)⟩
end Mono
