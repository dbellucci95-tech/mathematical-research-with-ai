import Common

/-!
Extremal sources in a finite relation. The edge chain of a path
from a fixed source cannot be cancelled by paths starting strictly
lower at the highest edge of that path. The opposite order supplies
the corresponding assertion at the lowest edge.
-/
noncomputable section
open scoped Classical
namespace Mono.Power.Lift
universe u
variable {A H : Type u} [LinearOrder H] {F : H → List A → H} {w : List A}

private theorem edge_nonneg (F : H → List A → H) (g : H) (p : List A) (e : H × A) :
    0 ≤ chain F g p e := by
  induction p generalizing g with
  | nil => simp [chain]
  | cons a t ih =>
    rw [chain, Pi.add_apply]
    apply add_nonneg _ (ih _)
    split <;> simp

/-- An edge in the chain whose source is strictly above every source in
the chains from smaller starts. Compare the first source with that
chosen recursively in the tail. -/
private theorem highest (d : Action w F) (p : List A) (np : p ≠ []) (g : H) :
    ∃ e, 0 < chain F g p e ∧
      ∀ k, k < g → ∀ f, chain F k p f ≠ 0 → f.1 < e.1 := by
  induction p generalizing g with
  | nil => exact False.elim (np rfl)
  | cons a t ih =>
    have hp : 0 < chain F g (a :: t) (g,a) := by
      rw [chain, Pi.add_apply, if_pos rfl]
      exact add_pos_of_pos_of_nonneg zero_lt_one (edge_nonneg _ _ _ _)
    have hsplit : ∀ k f, chain F k (a :: t) f ≠ 0 →
        f = (k,a) ∨ chain F (F k [a]) t f ≠ 0 := by
      intro k f hf
      by_cases eq : f = (k,a)
      · exact Or.inl eq
      · rw [chain, Pi.add_apply, if_neg eq, zero_add] at hf
        exact Or.inr hf
    by_cases h : t = []
    · refine ⟨(g,a), hp, ?_⟩
      intro k hk f hf
      rcases hsplit k f hf with rfl | hn
      · exact hk
      · simp [h,chain] at hn
    obtain ⟨e, he, higher⟩ := ih h (F g [a])
    rcases le_total g e.1 with hle | hle
    · refine ⟨e, ?_, ?_⟩
      · rw [chain, Pi.add_apply]
        apply add_pos_of_nonneg_of_pos _ he
        split <;> simp
      intro k hk f hf
      rcases hsplit k f hf with rfl | hn
      · exact lt_of_lt_of_le hk hle
      · exact higher _ (d.right hk [a]) _ hn
    · refine ⟨(g,a), hp, ?_⟩
      intro k hk f hf
      rcases hsplit k f hf with rfl | hn
      · exact hk
      · exact lt_of_lt_of_le (higher _ (d.right hk [a]) _ hn) hle

private theorem upper_source (d : Action w F) (hw : w ≠ []) (g : H) (c : H →₀ ℚ)
    (hs : ∀ e, chain F g w e = 0 →
      ∑ h ∈ c.support, c h * chain F h w e = 0) : ∀ h ∈ c.support, h ≤ g := by
  intro h hm
  let k := c.support.max' ⟨h,hm⟩
  have hk : k ∈ c.support := Finset.max'_mem _ _
  apply le_trans (Finset.le_max' c.support h hm)
  apply le_of_not_gt
  intro hg
  obtain ⟨e,he,hu⟩ := highest d w hw k
  have vanish (l : H) (hl : l < k) : chain F l w e = 0 := by
    by_contra hn
    exact (lt_irrefl e.1) (hu l hl e hn)
  have hz := hs e (vanish g hg)
  rw [Finset.sum_eq_single_of_mem k hk] at hz
  · exact mul_ne_zero (Finsupp.mem_support_iff.mp hk) he.ne' hz
  · intro l hl hn
    rw [vanish l (lt_of_le_of_ne (Finset.le_max' c.support l hl) hn),mul_zero]

private theorem reverse_chain (F : H → List A → H) (g : H) (p : List A) :
    chain (H := Hᵒᵈ) F g p = chain F g p := by
  induction p generalizing g with
  | nil => simp only [chain]
  | cons a t ih =>
    rw [chain, chain, ih]
    congr 1

/-- A rational linear combination of root chains carried by the edges of
a single root chain is a scalar multiple of that chain. -/
theorem proportional (d : Action w F) (hw : w ≠ []) (g : H) (v : H × A → ℚ)
    (hv : v ∈ relations F w) (hs : ∀ e, chain F g w e = 0 → v e = 0) :
    ∃ c : ℚ, v = c • chain F g w := by
  unfold relations at hv
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
  have hupper := upper_source d hw g c hs
  have dual : Action (H := Hᵒᵈ) w F :=
    ⟨fun {_ _} h p => d.right h p, d.nil, d.mul, d.root⟩
  have hlower := upper_source (H := Hᵒᵈ) dual hw g c (by
    simp only [reverse_chain]
    exact hs)
  refine ⟨c g, ?_⟩
  unfold Finsupp.sum
  apply Finset.sum_eq_single g
  · intro h hm hn
    exact False.elim (hn (le_antisymm (hupper h hm) (hlower h hm)))
  · intro hn
    have hz : c g = 0 := not_ne_iff.mp (fun h => hn (Finsupp.mem_support_iff.mpr h))
    simp only [hz,zero_smul]

end Mono.Power.Lift
