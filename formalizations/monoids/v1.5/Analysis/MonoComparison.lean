import MonoVectors
noncomputable section
namespace Integral
open Mono MulOpposite Function
universe u
variable {A B C T U M N : Type u} [AddCommGroup M] [AddCommGroup N]
variable {x y : List A}
theorem bind_map {D : Type u} [Ring D] [Module D M] [Module D N]
    (f : M →ₗ[D] N) (g : T → M) (k : U → N) (d : T → Lin U)
    (h : ∀ a, f (g a) = val k (d a)) (z : Lin T) :
    f (val g z) = val k (z.bind d) := by
  induction z <;> simp [Lin.bind,val,h, *]
theorem act_word (x y s t : List A) (z : Lin (List A)) :
    val (basisWord x y) (z.bind (fun v => .gen (s ++ v ++ t))) =
    outer x y s t • val (basisWord x y) z := by
  induction z <;> simp only [Lin.bind,val,smul_zero,smul_add,smul_neg, action_word, *]
theorem act_free (x y s t : List A) (z : Lin (Basis A B)) :
    val (basic x y) (action s t z) = outer x y s t • val (basic x y) z := by
  unfold action
  induction z <;> simp only [Lin.bind,val,smul_zero,smul_add,smul_neg, action_basic, *]

def induced (x y : List A) [Module (E x y) M] (g : T → M) (d : Basis A B → Lin T) :
    Free x y B →ₗ[E x y] M := Finsupp.linearCombination (E x y) (fun b => val g (d ([],b,[])))

theorem induced_aug {e : Basis A B → Lin (List A)} (h : AugMap x y e) (z : Lin (Basis A B)) :
    induced x y (basisWord x y) e (val (basic x y) z) = val (basisWord x y) (z.bind e) := by
  apply bind_map
  rintro ⟨s,b,t⟩
  have H := (word_iff x y _ _).mp (h.2 s t ([],b,[]))
  rw [act_word] at H
  simp only [act,List.append_nil,List.nil_append] at H
  rw [induced,basic,Finsupp.linearCombination_single]
  exact H.symm

theorem induced_bi {d : Basis A B → Lin (Basis A C)} (h : BiMap x y d) (z : Lin (Basis A B)) :
    induced x y (basic x y) d (val (basic x y) z) = val (basic x y) (z.bind d) := by
  apply bind_map
  rintro ⟨s,b,t⟩
  have H := (basic_iff x y _ _).mp (h.2 s t ([],b,[]))
  rw [act_free] at H
  simp only [act,List.append_nil,List.nil_append] at H
  rw [induced,basic,Finsupp.linearCombination_single]
  exact H.symm

theorem finite_listed (h : Listed B) : Finite B := by
  obtain ⟨l,hl⟩ := h
  exact Finite.of_surjective l.get (fun b => List.mem_iff_get.mp (hl b))
theorem listed_finite [Finite B] : Listed B := by
  classical
  letI := Fintype.ofFinite B
  exact ⟨Finset.univ.toList,by simp⟩

theorem ordinary_of_free (h : FreeInfinity x y) : Ordinary x y := by
  obtain ⟨B,hB,e,d,he,hd,hs,hk,hm⟩ := h
  apply FPH.all_iff_resolution.mpr
  refine ⟨fun i => Free x y (B i),fun _ => inferInstance,fun _ => inferInstance,
    fun i => ?_,fun _ => inferInstance,induced x y (basisWord x y) e,
    fun i => induced x y (basic x y) (d i),?_,?_,?_⟩
  · haveI := finite_listed (hB i)
    infer_instance
  · intro v
    obtain ⟨w,rfl⟩ := word_surj x y v
    obtain ⟨z,hz⟩ := hs w
    exact ⟨_,(induced_aug he z).trans ((word_iff x y _ _).mp hz)⟩
  · intro a
    obtain ⟨z,rfl⟩ := basic_surj x y a
    rw [induced_aug he]
    change val (basisWord x y) _ = val (basisWord x y) .zero ↔ _
    rw [← word_iff,hk]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨_,(induced_bi (hd 0) b).trans ((basic_iff x y _ _).mp hb)⟩
    · rintro ⟨u,hu⟩
      obtain ⟨b,rfl⟩ := basic_surj x y u
      exact ⟨b,(basic_iff x y _ _).mpr ((induced_bi (hd 0) b).symm.trans hu)⟩
  · intro i a
    obtain ⟨z,rfl⟩ := basic_surj x y a
    rw [induced_bi (hd i)]
    change val (basic x y) _ = val (basic x y) .zero ↔ _
    rw [← basic_iff,hm]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨_,(induced_bi (hd (i+1)) b).trans ((basic_iff x y _ _).mp hb)⟩
    · rintro ⟨u,hu⟩
      obtain ⟨b,rfl⟩ := basic_surj x y u
      exact ⟨b,(basic_iff x y _ _).mpr ((induced_bi (hd (i+1)) b).symm.trans hu)⟩
end Integral
