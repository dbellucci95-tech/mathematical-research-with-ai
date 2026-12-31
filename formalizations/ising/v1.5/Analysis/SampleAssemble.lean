import SampleEndpoint
noncomputable section
namespace Kinetic.Uniform.Grid
open Ising
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {b k : ℝ} {nk : k ≠ 0} {e : Bool} {m : Fin 7}
abbrev Slot (e : Bool) (m : Fin 7) := Fin (block e m).length
abbrev Choice (e : Bool) (m : Fin 7) := Slot e m → Test

def selected (b k : ℝ) (nk : k ≠ 0) {e : Bool} {m : Fin 7} (rows : Choice e m) :
    Sample.MatR (block e m).length :=
  Matrix.of fun i j => likelihood b k nk m (rows i).1 (rows i).2 (point e m j)

/-- Each stored column uses the state at j. In particular there is no
    transposition of the selected word and the state in the residual test. -/
def Within (b k : ℝ) (nk : k ≠ 0) {e : Bool} {m : Fin 7}
    (rows : Choice e m) (cols : Sample.Rows) :=
  ∀ i j : Slot e m, |(Sample.D:ℝ) *
    rounded Sample.D b k nk (terminal (rows i).2) (steps (rows i).1) (point e m j) -
    Sample.entry cols i.val j.val| ≤ 628

def Closed (b k : ℝ) (nk : k ≠ 0) (e : Bool) (m : Fin 7) :=
  ∃ rows : Choice e m, (∀ i, (rows i).1 ∈ menu e) ∧ IsUnit (selected b k nk rows)

theorem close {rows : Choice e m} {cols : Sample.Rows}
    (ok : ∀ i, (rows i).1 ∈ menu e) (h : Sample.Robust (block e m).length cols)
    (w : Within b k nk rows cols) : Closed b k nk e m := by
  refine ⟨rows,ok,h _ ?_⟩
  intro i j
  have bu : Box (terminal (rows i).2) := by
    intro x
    simp only [terminal]
    split <;> norm_num
  have l : (steps (rows i).1).length ≤ 4 := by
    simpa only [steps,List.length_map] using ((menu_iff _ _).mp (ok i)).2.1
  have u := scaled_error b k nk bu _ l (point e m j)
  simp only [selected,Matrix.of_apply,likelihood,(point_spec e m j).2,if_true,transfer_history]
  apply (abs_sub_le _ ((Sample.D:ℝ) *
    rounded Sample.D b k nk (terminal (rows i).2) (steps (rows i).1) (point e m j)) _).trans
  exact (add_le_add u.le (w i j)).trans (by norm_num)

theorem restrict_row (rows : Choice e m) (ok : ∀ i, (rows i).1 ∈ menu e)
    (v : Col e → ℝ) (i : Slot e m) :
    (endpoint b k nk e).mulVec v (m,⟨(rows i).1, ok i⟩,(rows i).2) =
      (selected b k nk rows).mulVec (fun j => v ⟨m,j⟩) i := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sigma,endpoint,Matrix.of_apply]
  rw [Finset.sum_eq_single m]
  · rfl
  · intro l _ ne
    apply Finset.sum_eq_zero
    intro j _
    have n : l.val ≠ m.val := fun h => ne (Fin.ext h)
    simp only [likelihood,(point_spec _ _ _).2,if_neg n,zero_mul]
  · simp

theorem certified_rank (h : ∀ m, Closed b k nk e m) :
    endpointRank b k nk e = if e then 64 else 40 := by
  have inj : Function.Injective (endpoint b k nk e).mulVecLin := by
    intro u v eq
    funext c
    obtain ⟨m,j⟩ := c
    obtain ⟨rows,ok,good⟩ := h m
    apply congrFun (a:=j)
    apply Matrix.mulVec_injective_iff_isUnit.mpr good
    funext i
    rw [←restrict_row rows ok u,←restrict_row rows ok v]
    exact congrFun eq _
  rw [endpointRank,LinearMap.finrank_range_of_inj inj,Module.finrank_pi,col_count]

/-- A list specification keeps the proof of dimension out of the computation. -/
def Matches (b k : ℝ) (nk : k ≠ 0) (e : Bool) (m : Fin 7)
    (rows : List Test) (cols : Sample.Rows) :=
  ∀ i : Fin rows.length, ∀ j : Slot e m,
    |(Sample.D:ℝ) * rounded Sample.D b k nk (terminal (rows.get i).2)
      (steps (rows.get i).1) (point e m j) - Sample.entry cols i.val j.val| ≤ 628

theorem via_list {r : ℕ} (rows : List Test) (cols : Sample.Rows)
    (dim : (block e m).length = r) (s : rows.length = r)
    (ok : ∀ t ∈ rows, t.1 ∈ menu e) (h : Sample.Robust r cols)
    (w : Matches b k nk e m rows cols) : Closed b k nk e m := by
  let f : Choice e m := fun i => rows.get (i.cast (dim.trans s.symm))
  exact close (rows:=f) (fun _ => ok _ (List.get_mem _ _)) (dim.symm ▸ h)
    (fun i j => w (i.cast (dim.trans s.symm)) j)

end Kinetic.Uniform.Grid
