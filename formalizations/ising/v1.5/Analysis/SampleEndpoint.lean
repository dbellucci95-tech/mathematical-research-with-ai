import SampleMenu
noncomputable section
namespace Kinetic.Uniform.Grid
open Ising
open scoped Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

abbrev Col (extra : Bool) := (k : Fin 7) × Fin (block extra k).length
abbrev Word (extra : Bool) := {w : List Letter // w ∈ menu extra}
abbrev Row (extra : Bool) := Fin 7 × Word extra × Fin 7
abbrev Test := List Letter × Fin 7

def point (e : Bool) (k : Fin 7) (j : Fin (block e k).length) :=
  decode ((block e k).get j)

theorem point_spec (e : Bool) (k : Fin 7) (j : Fin (block e k).length) :
    keep e (point e k j) ∧ tally (point e k j) = k.val :=
  (block_iff _ _ _).mp (List.get_mem _ _)

theorem point_bijective (e : Bool) : Function.Bijective
    (fun c : Col e => (⟨point e c.1 c.2,(point_spec e c.1 c.2).1⟩ : {x : X 6 // keep e x})) := by
  constructor
  · rintro ⟨k,i⟩ ⟨l,j⟩ eq
    have h : point e k i = point e l j := congrArg Subtype.val eq
    have p := (point_spec e k i).2
    rw [h,(point_spec e l j).2] at p
    have t : l = k := Fin.ext p
    subst l
    have hi := List.nodup_iff_injective_get.mp (block_nodup e k) (decode_bijective.injective h)
    subst j
    rfl
  · rintro ⟨x,h⟩
    obtain ⟨s,rfl⟩ := decode_bijective.surjective x
    have t : ∀ a : Fin 64, tally (decode a) < 7 := by decide +kernel
    let k : Fin 7 := ⟨tally (decode s),t s⟩
    have a := (block_iff e k s).mpr ⟨h,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp a
    exact ⟨⟨k,j⟩,Subtype.ext (congrArg decode hj)⟩

theorem col_count (e : Bool) : Fintype.card (Col e) = if e then 64 else 40 := by
  simp only [Col,Fintype.card_sigma,Fintype.card_fin, Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero]
  cases e <;> decide +kernel

def terminal (j : Fin 7) (x : X 6) : ℝ := if tally x = j.val then 1 else 0
def steps (w : List Letter) : List FilterStep := w.map fun a => (a,fun _ => True)

def transfer (b k : ℝ) (nk : k ≠ 0) (w : List Letter) :=
  (w.map fun a => trueM b k nk (freq a)).prod

theorem transfer_history (b k : ℝ) (nk : k ≠ 0) (w : List Letter) (u : X 6 → ℝ) :
    (transfer b k nk w).mulVec u = history b k nk u (steps w) := by
  induction w with
  | nil => simp [transfer,steps,history]
  | cons a w ih =>
    rw [show transfer b k nk (a::w) = trueM b k nk (freq a) * transfer b k nk w from rfl,
      ← Matrix.mulVec_mulVec,ih]
    funext x
    simp [steps,history]

def likelihood (b k : ℝ) (nk : k ≠ 0) (m : Fin 7) (w : List Letter) (j : Fin 7) (x : X 6) :=
  if tally x = m.val then (transfer b k nk w).mulVec (terminal j) x else 0

theorem one_symm (b k : ℝ) (nk : k ≠ 0) (m : Fin 7) (w : List Letter) (j : Fin 7)
    (hw : w ∈ menu false) : Ising.Symmetric (likelihood b k nk m w j) := by
  have H (s : List Letter) (e : s.count .C = 0) :
      Ising.Symmetric ((transfer b k nk s).mulVec (terminal j)) := by
    induction s with
    | nil =>
      intro x
      simp [transfer,terminal,tally_reflect]
    | cons a s ih =>
      have A : a ≠ .C ∧ s.count .C = 0 := by
        cases a <;> simp [List.count_cons] at e ⊢ <;> exact e
      have sym : ∀ i, freq a (rev i) = freq a i := by
        cases a
        · exact fun _ => rfl
        · exact clock_symm 0 (by decide) 11
        · exact False.elim (A.1 rfl)
      have ev := sample_symm (Kinetics.heat b k nk) _ sym (3/20)
      rw [show transfer b k nk (a::s) = trueM b k nk (freq a) * transfer b k nk s from rfl,
        ← Matrix.mulVec_mulVec]
      intro x
      simp only [Matrix.mulVec,dotProduct]
      rw [← Equiv.sum_comp (reflection 6)]
      apply Finset.sum_congr rfl
      intro y _
      change sample _ _ _ (reflect x) (reflect y) *
        (transfer b k nk s).mulVec (terminal j) (reflect y) = _
      rw [ev,ih A.2 y]
      rfl
  have eq : w.count .C = 0 := Nat.eq_zero_of_le_zero ((menu_iff _ _).mp hw).2.2
  intro x
  rw [likelihood,likelihood,tally_reflect,H w eq x]

def endpoint (b k : ℝ) (nk : k ≠ 0) (e : Bool) : Matrix (Row e) (Col e) ℝ :=
  Matrix.of fun r c => likelihood b k nk r.1 r.2.1.val r.2.2 (point e c.1 c.2)

def endpointRank (b k : ℝ) (nk : k ≠ 0) (e : Bool) :=
  Module.finrank ℝ (LinearMap.range (endpoint b k nk e).mulVecLin)

theorem upper (b k : ℝ) (nk : k ≠ 0) (e : Bool) :
    endpointRank b k nk e ≤ if e then 64 else 40 := by
  apply (LinearMap.finrank_range_le _).trans
  rw [Module.finrank_pi,col_count]

end Kinetic.Uniform.Grid
