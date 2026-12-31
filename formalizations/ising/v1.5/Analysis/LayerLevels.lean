import LayerOperationalSpec
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} {L : List (X n)} {T U K : Mat n ℝ}

def countUp (x : X n) : Fin (n+1) :=
  ⟨(Finset.univ.filter (fun i => x i = true)).card, by
    have e := Finset.card_le_univ (Finset.univ.filter (fun i => x i = true))
    rw [Fintype.card_fin] at e; omega⟩

def reading (i : Fin (n+1)) : ℤ := 2*(i.val : ℤ)-n

theorem sensor_count (x : X n) : sensor x = reading (countUp x) := by
  have v (i : Fin n) : Ising.sign (x i) = 2*(if x i then 1 else 0)-1 := by
    cases x i <;> decide
  simp only [sensor,v,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,reading,countUp]
  simp
theorem reading_inj : Function.Injective (reading (n:=n)) := by
  intro i j e
  unfold reading at e
  omega

theorem count_surj : Function.Surjective (countUp (n:=n)) := by
  intro i
  let x : X n := fun j => decide (j.val < i.val)
  refine ⟨x,Fin.ext ?_⟩
  change (Finset.univ.filter (fun j => x j = true)).card = i.val
  refine Eq.trans ?_ (Finset.card_range i.val)
  refine Finset.card_bij (fun j _ => j.val) (by simp [x]) (fun _ _ _ _ e => Fin.ext e) ?_
  intro b hb
  rw [Finset.mem_range] at hb
  exact ⟨⟨b,by omega⟩,by simp [x,hb],rfl⟩

def byLevel (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] (X n → ℝ) where
  toFun g x := g (countUp x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem initialRange (l : StateList L) (T U K : Mat n ℝ) :
    space L T U K false 0 = LinearMap.range (byLevel n) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro f hf
    change Bounded L T U K false 0 f at hf
    suffices ∀ b j g, Bounded L T U K b j g → j = 0 → g ∈ LinearMap.range (byLevel n) from
      this _ _ _ hf rfl
    intro b j g hg
    induction hg with
    | start => exact fun _ => ⟨fun _ => 1,rfl⟩
    | observe a _ ih =>
      intro e
      obtain ⟨v,rfl⟩ := ih e
      refine ⟨fun i => if reading i = a then v i else 0,?_⟩
      unfold level
      rw [actDiag realOps l]
      funext x
      simp [realOps,sensor_count,byLevel]
    | _ => intro e; contradiction
  · rintro _ ⟨v,rfl⟩
    have hit (i : Fin (n+1)) :
        (fun x : X n => if countUp x = i then 1 else (0 : ℝ)) ∈ space L T U K false 0 := by
      apply Submodule.subset_span
      have g : Bounded L T U K false 0 (act realOps L (level realOps sensor (reading i)) (fun _ => 1)) :=
        .observe _ .start
      unfold level at g
      rw [actDiag realOps l] at g
      simpa only [realOps,sensor_count,reading_inj.eq_iff,mul_one] using g
    have eq : byLevel n v = ∑ i, v i • (fun x : X n => if countUp x = i then 1 else (0 : ℝ)) := by
      funext x
      simp [Finset.sum_apply,mul_ite,byLevel]
    rw [eq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hit i))

theorem initial_dimension (l : StateList L) (T U K : Mat n ℝ) :
    Module.finrank ℝ (space L T U K false 0) = n+1 := by
  have inj : Function.Injective (byLevel n) := by
    intro a b e
    funext i
    obtain ⟨x,rfl⟩ := count_surj i
    exact congrFun e x
  rw [initialRange l,LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]
end Kinetic.Layer
