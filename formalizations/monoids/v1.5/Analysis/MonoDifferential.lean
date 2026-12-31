import MonoIdeal
noncomputable section
namespace Integral
open Mono Function
universe u
variable {A : Type u} (x y : List A)

theorem descends : ∃ d : S A →+ Free x y A, ∀ z,
    d (val mon z) = val (basic x y) (z.bind deriv) := by
  choose t ht using word_surj ([] : List A) []
  let d (u : S A) := val (basic x y) ((t u).bind deriv)
  have he (z) : d (val mon z) = val (basic x y) (z.bind deriv) := by
    apply (basic_iff _ _ _ _).mp
    intro f _
    rw [eval_bind,eval_bind]
    exact (raw_iff _ _).mpr (ht _) _ (fun i j r => by rw [r])
  refine ⟨⟨⟨d,he .zero⟩,?_⟩,he⟩
  intro u v
  obtain ⟨a,rfl⟩ := word_surj [] [] u
  obtain ⟨b,rfl⟩ := word_surj [] [] v
  change d (val mon (.add a b)) = d (val mon a) + d (val mon b)
  rw [he,he,he]
  rfl

def D := (descends x y).choose
theorem D_val (z) : D x y (val mon z) = val (basic x y) (z.bind deriv) :=
  (descends x y).choose_spec z

theorem D_zero (u) (h : project x y u = 0) : D x y u = 0 ↔ u ∈ J2 x y := by
  obtain ⟨z,rfl⟩ := word_surj [] [] u
  rw [D_val,deriv_zero _ _ _ ((ideal_iff _ _ _).mpr h),square_iff]

theorem D_image (v) : v ∈ W x y ↔ ∃ u, project x y u = 0 ∧ D x y u = v := by
  rw [deriv_exact]
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨_,(ideal_iff _ _ _).mp h,D_val x y z⟩
  · rintro ⟨u,h,rfl⟩
    obtain ⟨z,rfl⟩ := word_surj [] [] u
    exact ⟨z,(ideal_iff _ _ _).mpr h,(D_val x y z).symm⟩

theorem mon_mul (a b : List A) : mon (a++b) = mon a * mon b :=
  map_mul (MonoidAlgebra.of ℤ _) (word [] [] a) (word [] [] b)

theorem D_context (s t : List A) (u) (h : project x y u = 0) :
    D x y (mon s * u * mon t) = outer x y s t • D x y u := by
  apply kernel_induction x y _ _ _ _ _ u h
  · simp
  · intro a b i j
    rw [mul_add,add_mul,map_add,i,j,map_add,smul_add]
  · intro a i
    rw [mul_neg,neg_mul,map_neg,i,map_neg,smul_neg]
  · intro a b k
    rw [mul_sub,sub_mul,← mon_mul,← mon_mul,← mon_mul,← mon_mul]
    rw [sub_eq_add_neg,sub_eq_add_neg]
    change D x y (val mon ((Lin.gen (s ++ a ++ t)).sub (.gen (s ++ b ++ t)))) =
      outer x y s t • D x y (val mon ((Lin.gen a).sub (.gen b)))
    rw [D_val,D_val,← act_free,← basic_iff]
    intro f hf
    simp only [Lin.sub,Lin.bind,Lin.eval,← sub_eq_add_neg,action,eval_bind]
    rw [deriv_context f hf k]
    simp only [deriv,← path_equivariant,List.append_nil,List.nil_append]
end Integral
