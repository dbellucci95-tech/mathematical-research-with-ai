import LayerShape
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ} [NeZero n] {A : M n → Prop} {L : List (X n)} {i j : Fin n}

def rate (r : Rates) (b c : Bool) (x : Pair) :=
   (if b then r.c else r.d) (t (if c then flip x else x))
def signatureFn (r : Rates) (x : Pair) (bc : Pair) :=
  rate r true bc.1 x * rate r false bc.2 x
theorem sigsep (r : Rates) (e : ¬ Constant r) : Function.Injective (signatureFn r) := by
  intro x y he
  apply signature r e
  exact Prod.ext (congrFun he (false,false)) (Prod.ext (congrFun he (true,false))
    (Prod.ext (congrFun he (false,true)) (congrFun he (true,true))))

namespace Ops
variable (h : Ops A L)
include h
theorem waybracket (k : Frame i j) {v w : Pair → ℝ} (p : A (directed i j true v))
    (m : A (directed i j false w)) : A (diagPair i j (fun z => v z * w z)) :=
  h.commGate k.a.notFixed (k.inn v) (k.out v) (k.inn w) (k.out w) p m

theorem waymul (k : Frame i j) (b : Bool) {w v : Pair → ℝ}
    (p : A (diagPair i j v)) (m : A (directed i j b w)) :
    A (directed i j b (fun z => v z * w z)) := by
  unfold diagPair at p
  refine Eq.mpr (congrArg A ?_) (h.scale (s b /2) (h.ad p m))
  funext x y
  have a := (k.inn v).1 x
  have c := (k.inn v).2 x
  have d := (k.out v).1 x
  have e := (k.out v).2 x
  simp only [directed,dir,reflect,Pi.add_apply,Pi.smul_apply,smul_eq_mul,tf,shift,mul_add]
  congr 1
  · by_cases eq : y = toggle i x
    · simp only [eq,a,d,toggleAt,show toggle i x (rev i) = x (rev i) by simp [toggle,Ne.symm k.a.notFixed],↓reduceIte]
      cases b <;> cases x i <;> norm_num [s,gate] <;> ring
    simp [eq]
  · by_cases eq : y = toggle (rev i) x
    · simp only [eq,c,e,toggleAt,show toggle (rev i) x i = x i by simp [toggle,k.a.notFixed],↓reduceIte]
      cases b <;> cases x (rev i) <;> norm_num [s,gate] <;> ring
    simp [eq]
theorem isolate (k : Frame i j) (r : Rates) (e : ¬ Constant r)
    (rates : ∀ b c, A (directed i j b (rate r b c))) (b : Bool) (w : Pair → ℝ) :
    A (directed i j b w) := by
  let U : Submodule ℝ (Pair → ℝ) := {
    carrier := {u | A (directed i j b u)}
    zero_mem' := by
      change A (directed i j b 0)
      refine Eq.mpr (congrArg A ?_) h.c.1
      funext x y
      simp [directed,dir,tf,shift,realOps]
    add_mem' := by
      intro a d ha hd
      change A (directed i j b a) at ha
      change A (directed i j b d) at hd
      refine Eq.mpr (congrArg A ?_) (h.add ha hd)
      funext x y
      simp only [directed,dir,tf,shift,Pi.add_apply]
      split <;> split <;> ring
    smul_mem' := by
      intro a v hv
      change A (directed i j b v) at hv
      refine Eq.mpr (congrArg A ?_) (h.scale a hv)
      funext x y
      simp only [directed,dir,tf,shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      split <;> split <;> ring }
  have stable : ∀ v ∈ U, ∀ bc : Pair, (fun z => signatureFn r z bc*v z) ∈ U :=
    fun v hv bc => h.waymul k b (h.waybracket k (rates true bc.1) (rates false bc.2)) hv
  have pos : ∀ z, rate r b false z ≠ 0 := by
    intro z; cases b
    · exact (r.dp z).ne'
    · exact (r.cp z).ne'
  exact interpolation Pair Pair (signatureFn r) (sigsep r e) U stable (rate r b false)
    (rates b false) pos w

theorem fromRates (k : Frame i j) (r : Rates) (e : ¬ Constant r)
    (rates : ∀ b c, A (directed i j b (rate r b c))) :
    A (D (spins i)) ∧ A (D (edge i j)) ∧ A (G i) := by
  have t := h.isolate k r e rates true (fun _ => 1)
  have f := h.isolate k r e rates false (fun _ => 1)
  have v := h.isolate k r e rates true (fun z => s z.2)
  refine ⟨?_,?_,h.rawG k.a.notFixed ?_⟩
  · simpa only [diagPair,spins,mul_one] using h.waybracket k t f
  · simpa only [diagPair,edge,mul_one] using h.waybracket k v f
  · refine Eq.mpr (congrArg A ?_) (h.add t f)
    funext x y
    simp only [directed,dir,reflect,tf,shift,Pi.add_apply]
    cases x i <;> cases x (rev i) <;> simp [gate] <;> ring
end Ops
end Kinetic.Layer
