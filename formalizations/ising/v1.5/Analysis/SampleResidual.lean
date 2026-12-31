import SampleSpec
noncomputable section
namespace Sample
open Matrix
variable {r : ℕ}
theorem sumL {α : Type} [AddCommMonoid α] {l : List α} (e : l.length = r) (f : Fin r → α)
    (h : ∀ i, l[i.val]'(by rw [e];exact i.isLt) = f i) : l.sum = ∑ i, f i := by
  have t : l = List.ofFn f := by
    apply List.ext_getElem (by simp [e])
    intro i hi _
    rw [List.getElem_ofFn]
    exact h ⟨i,by omega⟩
  rw [t,List.sum_ofFn]
theorem absL {l : Row} (e : l.length = r) (f : Fin r → ℝ)
    (h : ∀ i, ((l[i.val]'(by rw [e];exact i.isLt) : ℤ) : ℝ) = f i) :
    (absRow l : ℝ) = ∑ i, |f i| := by
  unfold absRow
  rw [Nat.cast_list_sum]
  apply sumL (by simp [e])
  intro i
  simp only [List.getElem_map,Int.cast_natAbs,Int.cast_abs,h i]
def grid (r : ℕ) (cols : Rows) : MatR r := Matrix.of (fun i j => entry cols i.val j.val)
def leftM (r : ℕ) (C : Rows) : MatR r := (grid r C)ᵀ
theorem entry_eq (cols : Rows) (i j : ℕ) (hj : j < cols.length) (hi : i < cols[j].length) :
    entry cols i j = (cols[j][i] : ℝ) := by
  simp [entry,List.getElem?_eq_getElem,hj,hi]
theorem dotL (u v : Row) (hu : u.length = r) (hv : v.length = r) :
    (dot u v : ℝ) = ∑ k : Fin r, (u[k.val]'(by omega) : ℝ) * (v[k.val]'(by omega) : ℝ) := by
  unfold dot
  rw [Int.cast_list_sum]
  apply sumL (by simp [hu,hv])
  intro k
  simp only [List.getElem_map,List.getElem_zipWith,Int.cast_mul]
theorem valid_bound {C cols : Rows} (h : valid r C cols = true) (i : Fin r) :
    (∑ j, |(if i=j then (D:ℝ)*F else 0) - (leftM r C * grid r cols) i j|) +
    20000*r*(∑ k, |leftM r C i k|) < (D:ℝ)*F := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨_,u⟩,v⟩,w⟩,all⟩ := h
  have hc : i.val < C.length := by omega
  have b := all _ (List.getElem_mem (show i.val < C.zipIdx.length by simpa using hc))
  simp only [List.getElem_zipIdx,zero_add,ok,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at b
  obtain ⟨len,bd⟩ := b
  have cast := (Nat.cast_lt (α:=ℝ)).mpr bd
  push_cast at cast
  have eq (k : Fin r) : leftM r C i k = (C[i.val][k.val]'(by omega) : ℝ) :=
    entry_eq _ _ _ hc (by omega)
  rw [absL len (fun k => leftM r C i k) (fun k => (eq k).symm)] at cast
  refine lt_of_eq_of_lt (congrArg (fun x : ℝ => x + _) ?_) cast
  symm
  apply absL (by simp [v])
  intro j
  have hj : j.val < cols.length := by omega
  have len' := w _ (List.getElem_mem hj)
  simp only [List.getElem_map,List.getElem_zipIdx,zero_add,Int.cast_sub,apply_ite Int.cast,
    Int.cast_ofNat,Int.cast_natCast,Nat.cast_mul,Matrix.mul_apply,eq]
  rw [dotL _ _ len len']
  congr 1
  · simp [Fin.ext_iff,eq_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [show grid r cols k j = (cols[j.val][k.val]'(by omega) : ℝ) from entry_eq _ _ _ hj (by omega)]
