import SampleHistory
import SpectralCount
noncomputable section
namespace Kinetic.Uniform.Grid
open Ising
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def params (revised : Bool) (b k : ℝ) :=
  if revised then Real.exp (2*b) = 1 ∧ Real.exp (4*k) = 1340
  else Real.exp (2*b) = 3/2 ∧ Real.exp (4*k) = 400

theorem admissible (z : Bool) : ∃ b k : ℝ, k ≠ 0 ∧ params z b k := by
  have E : ∀ a c : ℝ, 0 < a → 1 < c →
      ∃ b k : ℝ, k ≠ 0 ∧ Real.exp (2*b) = a ∧ Real.exp (4*k) = c := by
    intro a c p q
    refine ⟨Real.log a/2,Real.log c/4,ne_of_gt (div_pos (Real.log_pos q) (by norm_num)),?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
        mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),Real.exp_log p,
        Real.exp_log (lt_trans zero_lt_one q)]
    trivial
  cases z
  · exact E _ _ (by norm_num : (0:ℝ)<3/2) (by norm_num : (1:ℝ)<400)
  · exact E _ _ (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<1340)

def words : ℕ → List (List Letter)
  | 0 => [[]]
  | j+1 => [Letter.A,.B,.C].flatMap fun a => (words j).map (a :: ·)

theorem words_iff (w : List Letter) (n : ℕ) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w => cases a <;> simp [words,ih]

def menu (extra : Bool) : List (List Letter) :=
  ((words 1 ++ words 2 ++ words 3 ++ words 4).filter
    (fun w => decide (w.count .C ≤ extra.toNat)))

theorem menu_iff (extra : Bool) (w : List Letter) :
    w ∈ menu extra ↔ 0 < w.length ∧ w.length ≤ 4 ∧ w.count .C ≤ extra.toNat := by
  simp only [menu,List.mem_filter,List.mem_append,words_iff,decide_eq_true_eq]
  omega

theorem menu_lengths : (menu false).length = 30 ∧ (menu true).length = 79 := by decide +kernel
theorem menu_nodup : (menu false).Nodup ∧ (menu true).Nodup := by decide +kernel

/-- Site zero is the least significant bit. -/
def decode (x : Fin 64) : X 6 := fun i => x.val.testBit i.val
def encode (x : X 6) : ℕ := (x 0).toNat + 2*(x 1).toNat + 4*(x 2).toNat +
  8*(x 3).toNat + 16*(x 4).toNat + 32*(x 5).toNat

theorem decode_left : ∀ x : Fin 64, encode (decode x) = x.val := by decide +kernel

theorem decode_bijective : Function.Bijective decode := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => Fin.ext (by rw [←decode_left x,←decode_left y,h]),?_⟩
  simp [X,Fintype.card_fun]

theorem encode_injective : Function.Injective encode := by
  intro x y e
  obtain ⟨u,rfl⟩ := decode_bijective.surjective x
  obtain ⟨v,rfl⟩ := decode_bijective.surjective y
  rw [decode_left,decode_left] at e
  rw [Fin.ext e]

def tally (x : X 6) := (x 0).toNat + (x 1).toNat + (x 2).toNat +
  (x 3).toNat + (x 4).toNat + (x 5).toNat

theorem tally_sensor (x : X 6) : 2*(tally x : ℤ) = 6+sensor x := by
  have h (b : Bool) : Ising.sign b = 2*(b.toNat:ℤ)-1 := by cases b <;> decide
  simp [sensor,Fin.sum_univ_succ,h,tally]
  ring

theorem tally_reflect (x : X 6) : tally (reflect x) = tally x := by
  have p := tally_sensor (reflect x)
  rw [sensor_symm] at p
  have q := tally_sensor x
  omega

def keep (extra : Bool) (x : X 6) := extra = true ∨ encode x ≤ encode (reflect x)
instance (extra : Bool) (x : X 6) : Decidable (keep extra x) := inferInstanceAs
   (Decidable (extra = true ∨ encode x ≤ encode (reflect x)))

theorem keep_exists (x : X 6) : keep false x ∨ keep false (reflect x) := by
  simp only [keep,refl_refl]
  exact (le_total _ _).imp Or.inr Or.inr

theorem keep_unique {x y : X 6} (a : keep false x) (b : keep false y) (e : orbit x y) : x = y := by
  rcases e with rfl | rfl
  · rfl
  simp only [keep,refl_refl,Bool.false_eq_true,false_or] at a b
  exact encode_injective (le_antisymm a b)

def block (extra : Bool) (k : Fin 7) :=
  (List.finRange 64).filter fun s => decide (keep extra (decode s) ∧ tally (decode s) = k.val)

theorem block_iff (extra : Bool) (k : Fin 7) (s : Fin 64) :
    s ∈ block extra k ↔ keep extra (decode s) ∧ tally (decode s) = k.val := by
  simp only [block,List.mem_filter,decide_eq_true_eq,List.finRange,List.mem_ofFn,id_eq,exists_eq, true_and]

theorem block_nodup (extra : Bool) (k : Fin 7) : (block extra k).Nodup := by
  apply List.Nodup.filter
  exact List.nodup_finRange _

def widths (extra : Bool) := (List.finRange 7).map fun k => (block extra k).length

theorem widths_one : widths false = [1,4,9,12,9,4,1] := by decide +kernel
theorem widths_two : widths true = [1,6,15,20,15,6,1] := by decide +kernel

end Kinetic.Uniform.Grid
