import LayerZeroInv
noncomputable section
namespace Kinetic.Layer.Zero
open Ising
open scoped Classical
variable {n : ℕ} {T : Tags n} {x y : X n} {L : List (X n)} {A : M n → Prop}

theorem histAct (b ε τ : ℝ) (M' : M n)
    (h : ∀ f, Hist T L b ε τ f → Hist T L b ε τ (act realOps L M' f)) :
    inv L (span T L b ε τ) M' := by
  intro f hf
  let S := span T L b ε τ
  have add (a b : Vec n ℝ) : act realOps L M' (a+b) = act realOps L M' a + act realOps L M' b :=
    actAdd laws M' a b
  have smul (v : ℝ) (a : Vec n ℝ) : act realOps L M' (v • a) = v • act realOps L M' a :=
    actScalar laws M' v a
  refine Submodule.span_induction (p := fun g _ => act realOps L M' g ∈ S)
    (fun g e => Submodule.subset_span (h g e)) ?_ ?_ ?_ hf
  · have t := smul 0 0
    rw [zero_smul,zero_smul] at t
    change act realOps L M' 0 ∈ S
    rw [t]; exact S.zero_mem
  · intro a b _ _ ha hb; rw [add]; exact S.add_mem ha hb
  · intro v a _ ha; rw [smul]; exact S.smul_mem v ha

theorem site_spin (h : Ops A L) (b : ℝ) (i : Fin n)
    (m : A (D fun x => (sensor x : ℝ))) (q : A (site b i)) :
    A (D fun x => s (x i)) := by
  have off : A (tf i (fun x => c b (x i))) := by
    refine Eq.mpr (congrArg A ?_) (h.twice m q)
    funext x y
    by_cases e : y = toggle i x
    · subst y
      simp only [site,tf,shift,D,diagonal,realOps,Pi.sub_apply,Ne.symm (togSelfNe _ _),↓reduceIte,
        changeSum]
      push_cast
      rw [spin]
      cases x i <;> norm_num [s]
    by_cases a : x=y
    · simp [site,tf,shift,e,a,Ne.symm (togSelfNe _ _)]
    simp [site,tf,shift,e,a,D,diagonal,realOps]
  have z : A (tf i (fun x => 2*s (x i)*c b (x i))) := by
    refine Eq.mpr (congrArg A ?_) (h.ad m off)
    funext x y
    rw [smulShift]; simp [tf,shift,mul_ite]
  have g := h.mul z off
  unfold tf at g
  rw [h.twoProd] at g
  refine Eq.mpr (congrArg A ?_) (h.scale (2*c b true*c b false)⁻¹ g)
  funext x y
  have p := cpos b true
  have d := cpos b false
  simp only [shift,toggleTwice,toggleAt,Pi.smul_apply,smul_eq_mul,D,diagonal,realOps]
  by_cases e : x=y
  · rw [if_pos e,if_pos e.symm]
    cases x i <;> field_simp <;> ring
  simp [e,Ne.symm e]

theorem lower (T : Tags n) (l : StateList L) (b ε τ : ℝ) (ne : ε ≠ 0) (ht : 0 < τ) :
    constSpace T ≤ span T L b ε τ := by
  let S := span T L b ε τ
  let A := inv L S
  have h := invOps l S
  have q : A (gen b (fun _ => 1)) :=
    (recover b τ ht _ h).mp (histAct b ε τ _ (fun _ => Hist.base))
  have p : ∀ a, A (level realOps sensor a) :=
    fun a => histAct b ε τ _ (fun _ => Hist.observe a)
  have m : A (D fun x => (sensor x : ℝ)) :=
    classFunction laws l h.c h.one _ (fun _ _ e => congrArg Int.cast (e.observed laws p))
  have z (i : Fin n) (hi : i ∈ T) : A (D fun x => s (x i)) := by
    have d : A (gen b (clock i ε)) :=
      (recover b τ ht _ h).mp (histAct b ε τ _ (fun _ => Hist.tag i hi))
    apply site_spin h b i m
    have eq : gen b (clock i ε) = gen b (fun _ => 1) + ε • site b i := by
      unfold gen
      have e (k : Fin n) : clock i ε k • site b k = site b k + if k=i then ε • site b k else 0 := by
        by_cases r : k=i <;> simp [clock,r,add_smul]
      simp only [e,one_smul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    rw [eq] at d
    simpa only [add_sub_cancel_left,inv_smul_smul₀ ne] using h.scale ε⁻¹ (h.sub d q)
  intro f hf
  have dg : A (D f) := by
    apply classFunction laws l h.c h.one
    intro x y g
    apply hf
    apply info_iff.mpr
    refine ⟨?_,g.observed laws p⟩
    intro i hi
    have gt := g _ (z i hi)
    cases ex : x i <;> cases ey : y i <;> norm_num [ex,ey,s] at gt ⊢
  have u : act realOps L (diagonal realOps f) (fun _ => 1) ∈ S :=
    dg _ (Submodule.subset_span Hist.start)
  rw [actDiag realOps l] at u
  simpa only [realOps,mul_one] using u
end Kinetic.Layer.Zero
