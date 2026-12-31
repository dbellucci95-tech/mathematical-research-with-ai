import LayerTVSemigroup
import LayerZeroInfo
noncomputable section
namespace Kinetic.Layer.TV
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {x y : X n} {i j : Fin n}

omit [NeZero n] in
theorem le_sums (S R : Finset (Fin n)) (eq : S.card = R.card) (f g : Fin n → ℝ)
    (e : ∀ i ∈ S, ∀ j ∈ R, f i ≤ g j) : ∑ i ∈ S, f i ≤ ∑ j ∈ R, g j := by
  let v : ↥S ≃ ↥R := Fintype.equivOfCardEq (by simpa using eq)
  rw [← Finset.sum_attach S,← Finset.sum_attach R]
  rw [← show ∑ i ∈ S.attach, g (v i).val = ∑ j ∈ R.attach,g j.val from
    Finset.sum_equiv v (fun _ => by simp) (fun _ _ => rfl)]
  exact Finset.sum_le_sum fun i _ => e _ i.property _ (v i).property

theorem matching (p : sensor x = sensor y ∧ ∀ i : Fin n, i.val = 0 → x i = y i)
    (f g : Fin n → ℝ) (e : ∀ i j, x i = y j → (i=0 ↔ j=0) → f i ≤ g j) :
    ∑ i, f i ≤ ∑ i,g i := by
  let T : Finset (Fin n) := {0}
  have eq : Zero.info T x = Zero.info T y := by
    refine Zero.info_iff.mpr ⟨?_,p.1⟩
    intro i hi
    have := Finset.mem_singleton.mp hi
    exact p.2 _ (by rw [this];rfl)
  rw [← Finset.sum_add_sum_compl T,← Finset.sum_add_sum_compl T g]
  apply add_le_add
  · exact Finset.sum_le_sum fun i hi => e i i (p.2 _ (by rw [Finset.mem_singleton.mp hi];rfl)) Iff.rfl
  have q : (Tᶜ.filter fun i => x i = true).card = (Tᶜ.filter fun i => y i = true).card :=
    congrArg (fun h => h.2.val) eq
  have pp := Finset.filter_card_add_filter_neg_card_eq_card (s:=Tᶜ) (fun i => x i = true)
  have r := Finset.filter_card_add_filter_neg_card_eq_card (s:=Tᶜ) (fun i => y i = true)
  rw [← Finset.sum_filter_add_sum_filter_not Tᶜ (fun i => x i = true),
    ← Finset.sum_filter_add_sum_filter_not Tᶜ (fun i => y i = true) g]
  apply add_le_add
  · apply le_sums _ _ q
    intro i hi j hj
    simp only [Finset.mem_filter,T,Finset.mem_compl,Finset.mem_singleton] at hi hj
    exact e i j (hi.2.trans hj.2.symm) (iff_of_false hi.1 hj.1)
  apply le_sums _ _ (by omega)
  intro i hi j hj
  simp only [Finset.mem_filter,T,Finset.mem_compl,Finset.mem_singleton] at hi hj
  exact e i j (by cases a : x i <;> cases b : y j <;> simp [a,b] at hi hj ⊢) (iff_of_false hi.1 hj.1)
end Kinetic.Layer.TV
