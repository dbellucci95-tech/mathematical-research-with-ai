import SampleAssemble
namespace Kinetic.Uniform.Grid
open Ising
set_option maxHeartbeats 1000000
abbrev State := X 6
abbrev NatM := State → State → ℕ
abbrev D := Sample.D
theorem D_pos : 0 < (D:ℝ) := by norm_num [D,Sample.D]

/-- Matrix storage indexed by the release bit convention. -/
theorem valid_index (x : State) : encode x < 64 := by
  obtain ⟨i,rfl⟩ := decode_bijective.surjective x
  rw [decode_left]
  exact i.isLt

def cache {α : Type} (f : State → α) : State → α :=
  let v := Array.ofFn fun i : Fin 64 => f (decode i)
  fun x => v[encode x]'(by simp only [v,Array.size_ofFn]; exact valid_index x)

theorem cache_eq {α : Type} (f : State → α) : cache f = f := by
  funext x
  obtain ⟨i,rfl⟩ := decode_bijective.surjective x
  simp only [cache,Array.getElem_ofFn]
  exact congrArg f (congrArg decode (Fin.ext (decode_left i)))

def store (p : NatM) : NatM := cache fun x => cache (p x)
theorem store_eq (p : NatM) : store p = p := by simp only [store,cache_eq]

def field (z : Bool) : ℚ := if z then 1 else 3/2
def coupling (z : Bool) : ℚ := if z then 1340 else 400
def profileQ : Letter → Fin 6 → ℚ
 | .A => fun _ => 1
 | .B => fun i => if i = 0 then 12 else 1
 | .C => fun i => if i = 1 then 12 else 1

theorem profile_cast (a : Letter) : (fun i => (profileQ a i : ℝ)) = freq a := by
  funext i
  cases a <;> norm_num [freq,clock,profileQ] <;> split <;> norm_num

def calcQ (z : Bool) (a : Letter) (x y : State) : ℚ :=
  let r := fun i => profileQ a i * rationalRate (field z) (coupling z) x i
  if x = y then -(∑ i, r i)
  else ∑ i, if x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j then r i else 0

def base (z : Bool) (a : Letter) : NatM :=
  store fun x y => ⌊(D:ℚ)*((if x = y then 1 else 0) + (1/17)*calcQ z a x y)⌋₊

def weightQ (j : ℕ) := ((51:ℚ)/20)^j / j.factorial
def weightN (j : ℕ) := ⌊(D:ℚ)*(weightQ j/(∑ i ∈ Finset.range 33, weightQ i))⌋₊

def advance (q p : NatM) : NatM :=
  store fun x y => (∑ z, p x z * q z y)/D

def powN (q : NatM) : ℕ → NatM
  | 0 => fun x y => if x = y then D else 0
  | j+1 => advance q (powN q j)

def total (q : NatM) : NatM :=
  let powers := Array.ofFn fun i : Fin 33 => powN q i.val
  let c := Array.ofFn fun i : Fin 33 => weightN i.val
  store fun x y => (∑ i : Fin 33,
    c[i.val]'(by simp [c]) * (powers[i.val]'(by simp [powers])) x y) / D

def gridN (z : Bool) (a : Letter) := total (base z a)

noncomputable section
def realN (n : ℕ) : ℝ := (n:ℝ)/D

theorem floor_cast (x : ℚ) :
    realN ⌊(D:ℚ)*x⌋₊ = down D (x:ℝ) := by
  unfold realN down
  rw [← Int.floor_toNat,← Int.floor_toNat,← Rat.floor_cast (α:=ℝ)]
  simp

theorem cast_base (z : Bool) (b k : ℝ) (nk : k ≠ 0) (par : params z b k)
    (a : Letter) (x y : State) :
    realN (base z a x y) =
      floorM D (step (Matrix.of (Q (Kinetics.heat b k nk) (freq a)))) x y := by
  have E : Real.exp (2*b) = (field z : ℝ) ∧ Real.exp (4*k) = (coupling z : ℝ) := by
    cases z <;> norm_num [params,field,coupling] at par ⊢ <;> exact par
  have H := step_cast b k nk _ _ E.1 E.2 (profileQ a)
  rw [profile_cast] at H
  rw [floorM,Matrix.of_apply,← H,base,store_eq,floor_cast]
  change down D _ = down D ((rationalStep _ _ _ x y : ℚ) : ℝ)
  rw [rationalStep,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  have cq : calcQ z a x y = rationalQ (field z) (coupling z) (profileQ a) x y := by
    by_cases e : x = y
    · simp [calcQ,rationalQ,e]
    simp only [calcQ,rationalQ,Matrix.of_apply,changes,if_neg e]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [cq]

theorem cast_weight (j : ℕ) : realN (weightN j) = down D (weight j) := by
  rw [weightN,floor_cast]
  norm_num [weightQ,weight,coeff,trunc]

theorem dot_floor {ι : Type} (s : Finset ι) (f g : ι → ℕ) :
    realN ((∑ i ∈ s, f i * g i)/D) =
      down D (∑ i ∈ s, realN (f i)*realN (g i)) := by
  unfold realN
  simp only [div_mul_div_comm,←Finset.sum_div]
  rw [←down_mul D _ D_pos]
  simp only [Nat.cast_sum,Nat.cast_mul]

theorem cast_power (z : Bool) (b k : ℝ) (nk : k ≠ 0) (par : params z b k)
    (a : Letter) (j : ℕ) (x y : State) :
    realN (powN (base z a) j x y) =
      power D (step (Matrix.of (Q (Kinetics.heat b k nk) (freq a)))) j x y := by
  induction j generalizing x y with
  | zero =>
    rw [powN,power,Matrix.one_apply]
    by_cases e : x = y <;> simp [e,realN,div_self D_pos.ne']
  | succ j ih =>
    rw [powN,advance,store_eq,dot_floor,power,floorM,Matrix.of_apply,Matrix.mul_apply]
    simp only [ih,cast_base z b k nk par]

theorem cast_grid (z : Bool) (b k : ℝ) (nk : k ≠ 0) (par : params z b k)
    (a : Letter) (x y : State) :
    realN (gridN z a x y) = gridM D b k nk (freq a) x y := by
  simp only [gridN,total,store_eq,Array.getElem_ofFn,Fin.eta,gridM,transition,
    floorM,Matrix.of_apply,blend]
  rw [dot_floor,←Fin.sum_univ_eq_sum_range]
  simp only [cast_weight,cast_power z b k nk par]

end
end Kinetic.Uniform.Grid
