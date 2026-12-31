import MonoConormal
noncomputable section
namespace Integral
open Mono Function
universe u
variable {A : Type u} (x y : List A)
abbrev S (A : Type u) := R ([] : List A) []
abbrev mon (v : List A) : S A := basisWord [] [] v

theorem raw_iff (z t : Lin (List A)) :
    EqLin Eq z t ↔ val mon z = val mon t := by
  rw [← word_iff]
  constructor
  · exact fun h g _ => h g (fun i j e => congrArg g e)
  · exact fun h g _ => h g (fun i j e => congrArg g (rel_free e))

def factor : Presented ([] : List A) [] →* R x y where
  toFun := Quotient.lift (basisWord x y) (fun _ _ h => congrArg _ (rel_free h))
  map_one' := show MonoidAlgebra.of ℤ _ (1 : Presented x y) = 1 from map_one _
  map_mul' := by
    intro a b
    obtain ⟨s,rfl⟩ := word_onto [] [] a
    obtain ⟨t,rfl⟩ := word_onto [] [] b
    exact map_mul (MonoidAlgebra.of ℤ _) (word x y s) (word x y t)

def project : S A →ₐ[ℤ] R x y := MonoidAlgebra.lift ℤ _ _ (factor x y)
theorem project_mon (v) : project x y (mon v) = basisWord x y v := by
  rw [project,MonoidAlgebra.lift_of]
  rfl
theorem project_val (z) : project x y (val mon z) = val (basisWord x y) z := by
  induction z <;> simp only [map_zero,map_neg,map_add,val,project_mon, *]
theorem project_surj : Surjective (project x y) := by
  intro v
  obtain ⟨z,rfl⟩ := word_surj x y v
  exact ⟨_,project_val _ _ _⟩
theorem ideal_iff (z) : Mono.Ideal x y z ↔ project x y (val mon z) = 0 := by
  rw [Mono.Ideal,word_iff,project_val]
  rfl

/-- Additive span of all products of two arbitrary members of the two-sided kernel. -/
def J2 : AddSubgroup (S A) := AddSubgroup.closure
  {v | ∃ a b, project x y a = 0 ∧ project x y b = 0 ∧ v = a * b}

theorem diff_ker {a b} (h : Rel x y a b) : project x y (mon a - mon b) = 0 := by
  rw [map_sub,project_mon,project_mon]
  unfold basisWord
  rw [(word_eq x y).mpr h,sub_self]

theorem rect_mul (a b c d : List A) :
    val mon (rect (· ++ ·) a b c d) = (mon a - mon b) * (mon c - mon d) := by
  rw [sub_mul,mul_sub,mul_sub]
  simp only [val,rect,Lin.sub,← sub_eq_add_neg,mon,basisWord,word_mul,map_mul,sub_mul,mul_sub]

theorem square_mem {z} (h : Square x y z) : val mon z ∈ J2 x y := by
  induction h with
  | zero => exact (J2 x y).zero_mem
  | product h k =>
    exact AddSubgroup.subset_closure ⟨_,_,diff_ker x y h,diff_ker x y k,rect_mul _ _ _ _⟩
  | add _ _ h k => exact (J2 x y).add_mem h k
  | neg _ h => exact (J2 x y).neg_mem h
  | eqv _ k h => exact (raw_iff _ _).mp k ▸ h

def representedSquare : AddSubgroup (S A) where
  carrier := {u | ∃ z, Square x y z ∧ val mon z = u}
  zero_mem' := ⟨.zero,.zero,rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,h,rfl⟩ ⟨b,k,rfl⟩
    exact ⟨.add a b,.add h k,rfl⟩
  neg_mem' := by
    rintro _ ⟨a,h,rfl⟩
    exact ⟨.neg a,.neg h,rfl⟩

theorem kernel_induction (P : S A → Prop) (hz : P 0)
    (ha : ∀ a b, P a → P b → P (a+b)) (hn : ∀ a, P a → P (-a))
    (hg : ∀ a b, Rel x y a b → P (mon a - mon b)) (u) (hu : project x y u = 0) : P u := by
  obtain ⟨z,rfl⟩ := word_surj [] [] u
  obtain ⟨c,hc⟩ := ideal_generated ((ideal_iff x y z).mpr hu)
  have hc' : P (val mon (c.bind (generator x y))) := by
    clear hc
    induction c with
    | zero => exact hz
    | gen i =>
      simpa only [Lin.bind,generator,Lin.sub,val,sub_eq_add_neg] using hg _ _ (Rel.step i.1 i.2.2)
    | add _ _ i j => exact ha _ _ i j
    | neg _ i => exact hn _ i
  rw [← (raw_iff _ _).mp hc]
  exact hc'

theorem square_iff (z) : Square x y z ↔ val mon z ∈ J2 x y := by
  refine ⟨square_mem x y,fun h => ?_⟩
  let G := representedSquare x y
  have H : J2 x y ≤ G := by
    apply (AddSubgroup.closure_le G).mpr
    rintro _ ⟨a,b,ha,hb,rfl⟩
    apply kernel_induction x y (fun u => u * b ∈ G) (by simp; exact G.zero_mem)
      (by intro i j u v; rw [add_mul]; exact G.add_mem u v)
      (by intro i u; rw [neg_mul]; exact G.neg_mem u) _ a ha
    intro i j hij
    apply kernel_induction x y (fun u => (mon i - mon j) * u ∈ G) (by simp; exact G.zero_mem)
      (by intro a b u v; rw [mul_add]; exact G.add_mem u v)
      (by intro a u; rw [mul_neg]; exact G.neg_mem u) _ b hb
    intro k l hkl
    exact ⟨_,Square.product hij hkl,rect_mul i j k l⟩
  obtain ⟨u,hu,eq⟩ := H h
  exact hu.eqv ((raw_iff _ _).mpr eq)
end Integral
