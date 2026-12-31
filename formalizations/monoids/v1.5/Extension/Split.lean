import Common

noncomputable section
open scoped Classical
namespace Mono.Power.Lift
universe u
variable {A H : Type u} [LinearOrder H] {F : H → List A → H} {w : List A}

private theorem increment (d : Action w F) (g : H) (e : H × A) {i : ℕ} (hi : i < w.length) :
    chain F g (w.take (i+1)) e =
    chain F g (w.take i) e + if e = (F g (w.take i), w[i]) then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hi, chain_append d]
  simp only [chain, add_zero, Pi.add_apply]

private theorem prefix_mono (d : Action w F) (g : H) (e : H × A) :
    Monotone (fun i : ℕ => chain F g (w.take i) e) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < w.length
  · rw [increment d g e hi]
    split <;> simp
  · rw [List.take_of_length_le (by omega : w.length ≤ i),
        List.take_of_length_le (by omega : w.length ≤ i + 1)]

private theorem growth (d : Action w F) (g : H) {i j : ℕ} (hi : i < w.length) (h : i < j) :
    chain F g (w.take i) (F g (w.take i), w[i]) <
    chain F g (w.take j) (F g (w.take i), w[i]) := by
  refine lt_of_lt_of_le ?_ (prefix_mono d g _ (show i + 1 ≤ j from h))
  dsimp only
  rw [increment d _ _ hi]
  simp

/-- Cut immediately before the first traversal of the new edge. The subchain
has at least one edge and omits the new one, so cannot be a multiple of the
whole chain. All claims are at the given starting point. -/
theorem split_aux (d : Action w F) (g : H)
    (diff : ∃ i j : ℕ, i < j ∧ j < w.length ∧ F g (w.take i) = F g (w.take j) ∧ w[i]? ≠ w[j]?)
    (prop : ∀ (v : H × A → ℚ), v ∈ relations F w →
        (∀ e, chain F g w e = 0 → v e = 0) → ∃ c : ℚ, v = c • chain F g w) :
    ∃ i j : ℕ, i < w.length ∧ j < w.length ∧ F g (w.take i) = F g (w.take j) ∧
      chain F g (w.take i) - chain F g (w.take j) ∉ relations F w := by
  obtain ⟨i,j,hij,hj,same,neq⟩ := diff
  have hi := hij.trans hj
  let e : H × A := (F g (w.take j), w[j])
  let P (n : ℕ) := i ≤ n ∧ n < w.length ∧ F g (w.take n) = e.1 ∧ w[n]? = some e.2
  have ex : ∃ n, P n := ⟨j, hij.le, hj, rfl, List.getElem?_eq_getElem hj⟩
  let k := Nat.find ex
  obtain ⟨hik,hk,src,sym⟩ := (show P k from Nat.find_spec ex)
  have ik : i < k := lt_of_le_of_ne hik (by
    intro he
    apply neq
    rw [he,sym,List.getElem?_eq_getElem hj])
  have missing : ∀ n : ℕ, i ≤ n → n ≤ k →
      chain F g (w.take n) e = chain F g (w.take i) e := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ n h ih =>
      intro nk
      have hw : n < w.length := by omega
      have no : e ≠ (F g (w.take n),w[n]) := by
        intro he
        exact Nat.find_min ex (show n < k from nk)
          ⟨h,hw, (congrArg Prod.fst he).symm, by rw [he,List.getElem?_eq_getElem hw]⟩
      rw [increment d g e hw, if_neg no, add_zero, ih (by omega)]
  refine ⟨k,i,hk,hi,src.trans same.symm,?_⟩
  intro hm
  obtain ⟨c,hc⟩ := prop _ hm (by
    intro a ha
    rw [Pi.sub_apply, sub_eq_zero]
    have m := prefix_mono d g a
    refine le_antisymm ?_ (m hik)
    calc
      _ ≤ chain F g (w.take w.length) a := m hk.le
      _ = chain F g (w.take 0) a := by simp [ha,chain]
      _ ≤ _ := m (Nat.zero_le i))
  have pos : 0 < chain F g w e := by
    have m := prefix_mono d g e (Nat.zero_le j)
    have l := lt_of_le_of_lt m (growth d g hj hj)
    simpa [chain, e] using l
  have hce := congrFun hc e
  rw [Pi.sub_apply,missing k hik le_rfl,sub_self,Pi.smul_apply,smul_eq_mul] at hce
  have cz : c = 0 := (mul_eq_zero.mp hce.symm).resolve_right (ne_of_gt pos)
  rw [cz,zero_smul,sub_eq_zero] at hc
  have absurd := growth d g hi ik
  rw [hc] at absurd
  exact lt_irrefl _ absurd
end Mono.Power.Lift
