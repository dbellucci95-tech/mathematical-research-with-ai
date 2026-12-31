import LayerZeroInv
noncomputable section
namespace Kinetic.Layer.Zero
open Ising
open scoped Classical
variable {n : ℕ} {T : Tags n} {x y : X n} {L : List (X n)}

theorem evalGen (l : StateList L) (b : ℝ) (w : Fin n → ℝ) (f : F n) (x : X n) :
    act realOps L (gen b w) f x =
      ∑ i,w i * c b (x i) * (f (toggle i x) - f x) := by
  unfold act
  rw [sum_eq_Finset L l]
  simp only [gen,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,realOps,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [site,tf,shift,D,diagonal,realOps,mul_sub,sub_mul,Finset.sum_sub_distrib,mul_ite,ite_mul]

theorem equal_sums (S R : Tags n) (eq : S.card = R.card) (f g : Fin n → ℝ)
    (e : ∀ i ∈ S, ∀ j ∈ R, f i = g j) : ∑ i ∈ S, f i = ∑ j ∈ R, g j := by
  let v : ↥S ≃ ↥R := Fintype.equivOfCardEq (by simpa using eq)
  rw [← Finset.sum_attach S,← Finset.sum_attach R]
  exact Finset.sum_equiv v (fun _ => by simp) (fun i _ => e _ i.property _ (v i).property)

theorem invGen (l : StateList L) (b : ℝ) (w : Fin n → ℝ) (hw : ∀ i ∉ T, w i = 1) :
    inv L (constSpace T) (gen b w) := by
  intro f hf x y e
  change act realOps L (gen b w) f x = act realOps L (gen b w) f y
  rw [evalGen l,evalGen l,← Finset.sum_add_sum_compl T,← Finset.sum_add_sum_compl T (fun i =>
    w i * c b (y i) * (f (toggle i y)-f y))]
  have v := info_iff.mp e
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have d : info T (toggle i x) = info T (toggle i y) := by
      apply info_iff.mpr
      refine ⟨?_,by rw [changeSum,changeSum,v.2,v.1 i hi]⟩
      intro j hj
      simp only [toggle,v.1 i hi,v.1 j hj]
    rw [v.1 i hi,hf _ _ e,hf _ _ d]
  have z (i : Fin n) (hi : i ∈ Tᶜ) (j : Fin n) (hj : j ∈ Tᶜ) (a : x i = y j) :
      w i * c b (x i) * (f (toggle i x)-f x) = w j * c b (y j) * (f (toggle j y)-f y) := by
    have d : info T (toggle i x) = info T (toggle j y) := by
      apply info_iff.mpr
      refine ⟨?_,by rw [changeSum,changeSum,v.2,a]⟩
      intro k hk
      have nki : k ≠ i := fun e => Finset.mem_compl.mp hi (e ▸ hk)
      have nkj : k ≠ j := fun e => Finset.mem_compl.mp hj (e ▸ hk)
      simp [toggle,nki,nkj,v.1 k hk]
    rw [hw _ (Finset.mem_compl.mp hi),hw _ (Finset.mem_compl.mp hj),a,hf _ _ e,hf _ _ d]
  have q : (Tᶜ.filter fun i => x i = true).card = (Tᶜ.filter fun i => y i = true).card :=
    congrArg (fun h => h.2.val) e
  have p := Finset.filter_card_add_filter_neg_card_eq_card (s:=Tᶜ) (fun i => x i = true)
  have r := Finset.filter_card_add_filter_neg_card_eq_card (s:=Tᶜ) (fun i => y i = true)
  rw [← Finset.sum_filter_add_sum_filter_not Tᶜ (fun i => x i = true),
    ← Finset.sum_filter_add_sum_filter_not Tᶜ (fun i => y i = true)]
  apply congrArg₂ (· + ·)
  · apply equal_sums _ _ q
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    exact z i hi.1 j hj.1 (hi.2.trans hj.2.symm)
  apply equal_sums _ _ (by omega)
  intro i hi j hj
  rw [Finset.mem_filter] at hi hj
  exact z i hi.1 j hj.1 (by cases a : x i <;> cases b : y j <;> simp [a,b] at hi hj ⊢)

theorem upper (T : Tags n) (l : StateList L) (b ε τ : ℝ) (ht : 0 < τ) :
    span T L b ε τ ≤ constSpace T := by
  apply Submodule.span_le.mpr
  intro f hf
  change Hist T L b ε τ f at hf
  have h := invOps l (constSpace T)
  induction hf with
  | start => exact fun _ _ _ => rfl
  | observe a _ ih =>
    unfold level
    rw [actDiag realOps l]
    intro x y e
    simp only [(info_iff.mp e).2,ih x y e]
  | base _ ih =>
    exact (recover b τ ht _ h).mpr (invGen l b _ (fun _ _ => rfl)) _ ih
  | tag i hi _ ih =>
    have w : ∀ j ∉ T, clock i ε j = 1 := fun j hj =>
      if_neg (show j ≠ i by rintro rfl; contradiction)
    exact (recover b τ ht _ h).mpr (invGen l b _ w) _ ih

end Kinetic.Layer.Zero
