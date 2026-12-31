import LayerZero
noncomputable section
namespace Kinetic.Layer.Zero
open Ising
open scoped Classical
variable {n : ℕ} {T : Tags n} {x y : X n}

theorem info_surj (T : Tags n) : Function.Surjective (info T) := by
  rintro ⟨v,j⟩
  obtain ⟨B,h,e⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt_succ j.isLt)
  let x : X n := fun i => if a : i ∈ T then v ⟨i,a⟩ else decide (i ∈ B)
  refine ⟨x,Prod.ext ?_ (Fin.ext ?_)⟩
  · funext i; simp [info,x,i.property]
  change (Tᶜ.filter fun i => x i = true).card = j.val
  have eq : (Tᶜ.filter fun i => x i = true) = B := by
    ext i
    by_cases b : i ∈ T
    · have nb : i ∉ B := fun z => Finset.mem_compl.mp (h z) b
      simp [nb,b]
    simp [b,x]
  rw [eq,e]

def pull (T : Tags n) : (Data T → ℝ) →ₗ[ℝ] F n where
  toFun g x := g (info T x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimension (T : Tags n) :
    Module.finrank ℝ (constSpace T) = 2^T.card * (n - T.card + 1) := by
  have inj : Function.Injective (pull T) := by
    intro a b e
    funext j
    obtain ⟨x,rfl⟩ := info_surj T j
    exact congrFun e x
  have eq : constSpace T = LinearMap.range (pull T) := by
    apply le_antisymm
    · intro f hf
      choose r h using info_surj T
      refine ⟨fun z => f (r z),?_⟩
      funext x
      exact hf _ _ (h _)
    rintro _ ⟨g,rfl⟩ x y e
    exact congrArg g e
  rw [eq,LinearMap.finrank_range_of_inj inj,Module.finrank_pi]
  simp [Data,Fintype.card_fun,Finset.card_compl]

theorem sensor_parts (T : Tags n) (x : X n) :
    sensor x = (∑ i ∈ T,Ising.sign (x i)) + (2*((info T x).2.val:ℤ)-Tᶜ.card) := by
  rw [sensor,← Finset.sum_add_sum_compl T]
  congr 1
  have v (i : Fin n) : Ising.sign (x i) = 2*(if x i then 1 else 0)-1 := by cases x i <;> decide
  simp only [v,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,Finset.sum_const,info]
  simp

theorem info_iff : info T x = info T y ↔
    (∀ i ∈ T, x i = y i) ∧ sensor x = sensor y := by
  have e (h : ∀ i ∈ T, x i = y i) :
      ∑ i ∈ T, Ising.sign (x i) = ∑ i ∈ T, Ising.sign (y i) :=
    Finset.sum_congr rfl fun i hi => congrArg _ (h i hi)
  constructor
  · intro p
    have q : ∀ i ∈ T, x i = y i := fun i hi => congrFun (congrArg Prod.fst p) ⟨i,hi⟩
    exact ⟨q,by rw [sensor_parts T x,sensor_parts T y,e q,p]⟩
  rintro ⟨h,r⟩
  rw [sensor_parts T x,sensor_parts T y,e h] at r
  exact Prod.ext (funext fun i => h i.val i.property) (Fin.ext (by omega))
end Kinetic.Layer.Zero
