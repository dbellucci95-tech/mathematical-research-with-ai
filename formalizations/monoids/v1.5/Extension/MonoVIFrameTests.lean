import MonoVIFramePC
noncomputable section
namespace Integral.Chart
open Mono Function Finsupp MulOpposite
universe u

variable {A L : Type u} {r : List A} (f : L → Delta r) (p q : List L)

def idx (e : Mono.Frame r) (s : Outer f) : IX f p q :=
  (⟨_,e.1.val,s.1.val,e.1.property,s.1.property,rfl⟩,
   ⟨_,e.2.val,s.2.val,e.2.property,s.2.property,rfl⟩)

theorem idx_surj (i : IX f p q) : ∃ e s, idx f p q e s = i := by
  obtain ⟨a,t,h,k,j⟩ := i.1.property
  obtain ⟨b,v,l,m,n⟩ := i.2.property
  exact ⟨(⟨a,h⟩,⟨b,l⟩),(⟨t,k⟩,⟨v,m⟩),Prod.ext (Subtype.ext j.symm) (Subtype.ext n.symm)⟩

theorem idx_eq (e e' : Mono.Frame r) (s t : Outer f) :
    idx f p q e s = idx f p q e' t ↔ e = e' ∧
    Rel (p.map f) (q.map f) s.1.val t.1.val ∧ Rel (p.map f) (q.map f) s.2.val t.2.val := by
  constructor
  · intro h
    have l := congrArg (fun i : IX f p q => i.1.val) h
    have k := congrArg (fun i : IX f p q => i.2.val) h
    obtain ⟨a,_,b⟩ := (presentation_coordinates e.1.property e'.1.property (finish r) (finish r)).mp
      ((word_eq _ _).mp l)
    obtain ⟨_,c,d⟩ := (presentation_coordinates (start r) (start r) e.2.property e'.2.property).mp
      ((word_eq _ _).mp k)
    exact ⟨Prod.ext (Subtype.ext a) (Subtype.ext c),b,d⟩
  · rintro ⟨rfl,a,b⟩
    exact Prod.ext (Subtype.ext ((word_eq _ _).mpr (lift_relation a e.1.val [])))
      (Subtype.ext ((word_eq _ _).mpr (lift_relation b [] e.2.val)))

def vec (z : Mono.Frame r × ExtBasis f L) : IX f p q →₀ Free p q L :=
  single (idx f p q z.1 z.2.1) (basic p q z.2.2)

theorem test_iff (z t : Lin (Mono.Frame r × ExtBasis f L)) :
    EqLin (FrameRel f p q) z t ↔ val (vec f p q) z = val (vec f p q) t := by
  constructor
  · intro h
    apply Finsupp.ext
    intro i
    apply Finsupp.ext
    intro b
    apply Finsupp.ext
    intro w
    let l : E p q →+ ℤ := applyAddHom w
    let k : Free p q L →+ ℤ := l.comp (applyAddHom b)
    let g : (IX f p q →₀ Free p q L) →+ ℤ := k.comp (applyAddHom i)
    change g _ = g _
    rw [Integral.eval_val (vec f p q) g z,Integral.eval_val (vec f p q) g t]
    refine h _ ?_
    rintro ⟨e,s,u,a,v⟩ ⟨e',s',u',a',v'⟩ ⟨j,l1,l2,h1,h2,h3⟩
    have t1 : idx f p q e s = idx f p q e' s' := (idx_eq f p q _ _ _ _).mpr ⟨j,l1,l2⟩
    change Rel p q u u' at h1
    change a = a' at h2
    change Rel p q v v' at h3
    simp only [vec,t1,basic,outer,pair,h2,(word_eq p q).mpr h1,(word_eq p q).mpr h3]
  · intro h g hg
    choose s hs using word_onto p q
    choose e a ha using idx_surj f p q
    let k (i : IX f p q) (b : L) : E p q →+ ℤ := liftAddHom
      (fun z : Pairs p q => AddMonoidHom.mulRight (g (e i,a i,s z.1,b,s z.2.unop)))
    let d (i : IX f p q) : Free p q L →+ ℤ := liftAddHom (k i)
    let j : (IX f p q →₀ Free p q L) →+ ℤ := liftAddHom d
    have he : (fun i => j (vec f p q i)) = g := by
      funext i
      rcases i with ⟨w,o,u,b,v⟩
      let ii := idx f p q w o
      change liftAddHom d (single ii (single b (outer p q u v))) = _
      rw [liftAddHom_apply_single]
      unfold d
      rw [liftAddHom_apply_single]
      unfold k
      change liftAddHom _ (single (pair p q u v) (1:ℤ)) = _
      rw [liftAddHom_apply_single]
      change 1 * g (e ii,a ii,s (word p q u),b,s (word p q v)) = _
      rw [one_mul]
      obtain ⟨t1,t2,t3⟩ := (idx_eq f p q _ w _ o).mp (ha ii)
      exact hg _ _ ⟨t1,t2,t3,(word_eq p q).mp (hs _),rfl,(word_eq p q).mp (hs _)⟩
    have hh := congrArg j h
    rw [Integral.eval_val (vec f p q) j z,Integral.eval_val (vec f p q) j t,he] at hh
    exact hh
end Integral.Chart
