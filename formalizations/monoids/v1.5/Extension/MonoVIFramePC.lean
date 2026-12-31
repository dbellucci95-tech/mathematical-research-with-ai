import MonoVIFrameIdeals
noncomputable section
namespace Integral.Chart
open Mono Function Finsupp MulOpposite TensorProduct
universe u

variable {A L : Type u} {r : List A} (f : L → Delta r) (p q : List L)
abbrev IX := LI f p q × RI f p q
local notation "xx" => full f p
local notation "yy" => full f q

def pc (z : IX f p q × Pairs p q) : Pairs xx yy :=
  (lc f p q (z.1.1,z.2.1),op (rc f p q (z.1.2,z.2.2.unop)))

theorem pair_chart (hf : OneToOne f) :
    ∃ d : FreeImage (outer xx yy r r) (E p q) (IX f p q),
    ∀ i t, (d.iso (single i (pt t))).val = pt (pc f p q (i,t)) := by
  refine chart (direct (Pairs xx yy)) (direct (Pairs p q)) (pc f p q) ?_ ?_ ?_ ?_
  · intro z w h
    have l := lc_inj f p q hf (a₁:=(z.1.1,z.2.1)) (a₂:=(w.1.1,w.2.1)) (congrArg Prod.fst h)
    have t := rc_inj f p q hf (a₁:=(z.1.2,z.2.2.unop)) (a₂:=(w.1.2,w.2.2.unop))
      (congrArg (fun x => x.2.unop) h)
    obtain ⟨l1,l2⟩ := Prod.mk.inj l
    obtain ⟨t1,t2⟩ := Prod.mk.inj t
    exact Prod.ext (Prod.ext l1 t1) (Prod.ext l2 (congrArg op t2))
  · intro i t
    obtain ⟨z,e⟩ := lc_mem f p q i.1 t.1
    obtain ⟨w,h⟩ := rc_mem f p q i.2 t.2.unop
    refine ⟨pt (z,op w),?_⟩
    change pt _ * pt (pair xx yy r r) = pt _
    rw [← map_mul]
    exact congrArg pt (Prod.ext e.symm (congrArg op h.symm))
  · intro z
    obtain ⟨i,t,e⟩ := lc_hits f p q z.1
    obtain ⟨j,u,h⟩ := rc_hits f p q z.2.unop
    refine ⟨(i,j),(t,op u),?_⟩
    change pt z * pt (pair xx yy r r) = pt _
    rw [← map_mul]
    exact congrArg pt (Prod.ext e (congrArg op h))
  · intro t
    obtain ⟨v,w,rfl⟩ := pair_surj _ _ t
    refine ⟨(direct _).g (pair xx yy (expand (v.map f)) (sharp f w)),fun i u => ?_⟩
    rw [dot,embedding_single,dot]
    exact congrArg (direct _).g (Prod.ext (lc_mul f p q i.1 u.1 v) (congrArg op (rc_mul f p q i.2 u.2.unop w)))

end Integral.Chart
