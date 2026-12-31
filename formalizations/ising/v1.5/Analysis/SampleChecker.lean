import SampleInteger
namespace Kinetic.Uniform.Grid
open Ising
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

/-- Single pass through 33 successive integer powers. -/
def accum (q : NatM) : ℕ → NatM × NatM
 | 0 => (powN q 0,fun _ _ => 0)
 | n+1 =>
   let (u,v) := accum q n
   let c := weightN n
   (advance q u, store fun x y => v x y + c * u x y)

theorem accum_eq (q : NatM) (n : ℕ) :
    (accum q n).1 = powN q n ∧
    ∀ x y, (accum q n).2 x y = ∑ j ∈ Finset.range n, weightN j * powN q j x y := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    simp only [accum,powN,ih.1,store_eq,Finset.sum_range_succ,ih.2]
    exact ⟨trivial,fun _ _ => trivial⟩

def compute (z : Bool) (a : Letter) : NatM :=
  let v := (accum (base z a) 33).2
  store fun x y => v x y / D

theorem compute_eq (z : Bool) (a : Letter) : compute z a = gridN z a := by
  funext x y
  simp only [compute,gridN,total,store_eq,Array.getElem_ofFn,Fin.eta,
    (accum_eq (base z a) 33).2]
  rw [← Fin.sum_univ_eq_sum_range]

def kernels (z : Bool) : Letter → NatM :=
  let a := compute z .A
  let b := compute z .B
  let c := compute z .C
  fun u => match u with | .A => a | .B => b | .C => c

theorem kernels_eq (z : Bool) (a : Letter) : kernels z a = gridN z a := by
  cases a <;> exact compute_eq z _

def vector (M : Letter → NatM) (t : Fin 7) : List Letter → State → ℕ
 | [] => fun x => if tally x = t.val then D else 0
 | a::w =>
    let v := vector M t w
    cache fun x => (∑ y, M a x y * v y)/D

theorem cast_vector (z : Bool) (b k : ℝ) (nk : k ≠ 0) (par : params z b k)
    (t : Fin 7) (w : List Letter) (x : State) :
    realN (vector (kernels z) t w x) = rounded D b k nk (terminal t) (steps w) x := by
  induction w generalizing x with
  | nil =>
    by_cases h : tally x = t.val <;> simp [realN,vector,rounded,steps,terminal,h,div_self D_pos.ne']
  | cons a w ih =>
    rw [vector,cache_eq,dot_floor]
    simp only [kernels_eq,cast_grid z b k nk par,ih,steps, List.map_cons,rounded,
      if_true,Matrix.mulVec,dotProduct]

def stored (cols : Sample.Rows) (i j : ℕ) : ℤ := (cols[j]?.getD [])[i]?.getD 0

def compareBlock (M : Letter → NatM) (e : Bool) (m : Fin 7)
    (rows : List Test) (cols : Sample.Rows) : Bool :=
  decide (∀ i : Fin rows.length, ∀ j : Slot e m,
     |(vector M (rows.get i).2 (rows.get i).1 (point e m j):ℤ) -
       stored cols i.val j.val| ≤ 628)

theorem checker_sound {z : Bool} {b k : ℝ} (nk : k ≠ 0) (par : params z b k)
    {e : Bool} {m : Fin 7} {rows : List Test} {cols : Sample.Rows}
    (h : compareBlock (kernels z) e m rows cols = true) : Matches b k nk e m rows cols := by
  unfold compareBlock at h
  have H := of_decide_eq_true h
  intro i j
  rw [← cast_vector z b k nk par,realN,mul_div_cancel₀ _ D_pos.ne']
  have u := H i j
  change |(_ : ℝ) - ((stored cols i.val j.val:ℤ):ℝ)| ≤ _
  exact_mod_cast u

end Kinetic.Uniform.Grid
