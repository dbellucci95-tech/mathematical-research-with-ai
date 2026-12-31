import Common
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Prod.Lex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
Refining an ordered action by integrating edge counts in a rational vector
space. Each lift increases a uniform lower bound on the number of distinct
prefix values. No freeness or transitivity of the action is assumed.
-/

noncomputable section
open scoped Classical
namespace Mono.Power.Lift
universe u

/-- Rational vector spaces admit a translation-invariant linear order. -/
theorem ordered_space (W : Type u) [AddCommGroup W] [Module ℚ W] :
    ∃ (_ : LinearOrder W), ∀ a b c : W, a < b → a + c < b + c := by
  let I := Module.Free.ChooseBasisIndex ℚ W
  letI : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let r : W ≃ₗ[ℚ] (I →₀ ℚ) := Module.Free.repr ℚ W
  let e : W → Lex (I →₀ ℚ) := fun x => toLex (r x)
  have he : Function.Injective e := toLex.injective.comp r.injective
  letI : LinearOrder W := LinearOrder.lift' e he
  refine ⟨inferInstance, ?_⟩
  intro a b c h
  change e a < e b at h
  change toLex (r (a+c)) < toLex (r (b+c))
  rw [map_add r, map_add r]
  exact add_lt_add_right h (toLex (r c))

variable {A H : Type u} [LinearOrder H] {F : H → List A → H} {w : List A}

def states (F : H → List A → H) (g : H) (w : List A) : Finset H :=
  (Finset.range w.length).image (fun i => F g (w.take i))

theorem states_bound (F : H → List A → H) (g : H) (w : List A) :
    (states F g w).card ≤ w.length := by
  simpa only [Finset.card_range] using
    (Finset.card_image_le (s := Finset.range w.length) (f := fun i => F g (w.take i)))

theorem states_full (F : H → List A → H) (g : H) (w : List A) :
    (states F g w).card = w.length ↔
      Set.InjOn (fun i : ℕ => F g (w.take i)) (Set.Iio w.length) := by
  simpa only [states,Finset.card_range,Finset.coe_range] using
    (Finset.card_image_iff (s := Finset.range w.length) (f := fun i => F g (w.take i)))

def Splits (w : List A) : Prop :=
  ∀ {H : Type u} [LinearOrder H] {F : H → List A → H}, Action w F → ∀ g : H,
  ¬ Set.InjOn (fun i : ℕ => F g (w.take i)) (Set.Iio w.length) →
    ∃ i j : ℕ, i < w.length ∧ j < w.length ∧ F g (w.take i) = F g (w.take j) ∧
      chain F g (w.take i) - chain F g (w.take j) ∉ relations F w

def HasStates (w : List A) (n : ℕ) : Prop :=
  ∃ (H : Type u) (_ : LinearOrder H) (_ : H) (F : H → List A → H),
    Action w F ∧ ∀ g : H, n ≤ (states F g w).card

/-- The cocycle for the lift, reduced modulo all full-word chains. -/
def flux (F : H → List A → H) (w : List A) (g : H) (p : List A) :
    ((H × A) → ℚ) ⧸ (relations F w) :=
  (relations F w).mkQ (chain F g p)

theorem flux_add (d : Action w F) (g : H) (p q : List A) :
    flux F w g (p ++ q) = flux F w g p + flux F w (F g p) q := by
  simp only [flux,chain_append d,map_add]

theorem flux_root (F : H → List A → H) (w : List A) (g : H) :
    flux F w g w = 0 := by
  rw [flux,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨g,rfl⟩

theorem flux_distinct (F : H → List A → H) (w : List A) (g : H) (p q : List A)
    (h : chain F g p - chain F g q ∉ relations F w) :
    flux F w g p ≠ flux F w g q := by
  intro he
  apply h
  rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub,sub_eq_zero]
  exact he

theorem refine_once (s : Splits w) (n : ℕ) (hn : n < w.length)
    (ih : HasStates w n) : HasStates w (n+1) := by
  obtain ⟨H, oH, o, F, d, low⟩ := ih
  let W := ((H × A) → ℚ) ⧸ (relations F w)
  obtain ⟨oW, shift⟩ := ordered_space W
  let P := H ×ₗ W
  let proj : P → H := fun x => (ofLex x).1
  let L : P → List A → P :=
    fun x p => toLex (F (proj x) p, (ofLex x).2 + flux F w (proj x) p)
  have act : Action w L := by
    constructor
    · intro x y h p
      apply Prod.Lex.toLex_lt_toLex.mpr
      rcases Prod.Lex.lt_iff.mp h with h | ⟨h,k⟩
      · exact Or.inl (d.right h p)
      · change proj x = proj y at h
        right
        change F (proj x) p = F (proj y) p ∧
          (ofLex x).2 + flux F w (proj x) p < (ofLex y).2 + flux F w (proj y) p
        rw [h]
        exact ⟨rfl, shift _ _ _ k⟩
    · intro x
      simp only [L,proj,d.nil,flux,chain,map_zero,add_zero,Prod.mk.eta,toLex_ofLex]
    · intro x p q
      simp only [L,proj,d.mul,flux_add d,ofLex_toLex,add_assoc]
    · intro x
      simp only [L,proj,d.root,flux_root,add_zero,Prod.mk.eta,toLex_ofLex]
  refine ⟨P, inferInstance, toLex (o,0), L, act, ?_⟩
  intro x
  let S := states L x w
  have E : S.image proj = states F (proj x) w := by
    unfold S states
    rw [Finset.image_image]
    rfl
  have low' := low (proj x)
  rw [← E] at low'
  have upper : (S.image proj).card ≤ S.card := Finset.card_image_le
  by_cases large : n < (S.image proj).card
  · exact lt_of_lt_of_le large upper
  have small : ¬Set.InjOn (fun i : ℕ => F (proj x) (w.take i)) (Set.Iio w.length) := by
    intro hi
    have eq := (states_full F (proj x) w).mpr hi
    rw [← E] at eq
    exact large (eq.symm ▸ hn)
  obtain ⟨i,j,hi,hj,collision,diff⟩ := s d (proj x) small
  have strict : (S.image proj).card ≠ S.card := by
    intro he
    have inject := Finset.injOn_of_card_image_eq he
    have member (k : ℕ) (hk : k < w.length) : L x (w.take k) ∈ S :=
      Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩
    have eq : L x (w.take i) = L x (w.take j) :=
      inject (member i hi) (member j hj) collision
    have snd := congrArg (fun y : P => (ofLex y).2) eq
    exact flux_distinct _ _ _ _ _ diff (add_left_cancel snd)
  exact lt_of_le_of_lt low' (lt_of_le_of_ne upper strict)

theorem many_states (s : Splits w) (n : ℕ) (hn : n ≤ w.length) : HasStates w n := by
  induction n with
  | zero =>
    let F : PUnit.{u+1} → List A → PUnit.{u+1} := fun g _ => g
    exact ⟨PUnit.{u+1}, inferInstance, PUnit.unit, F,
      ⟨fun h _ => h, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩,fun _ => Nat.zero_le _⟩
  | succ n ih => exact refine_once s n hn (ih (Nat.le_of_succ_le hn))

theorem refinement_suffices (hp : Primitive w) (s : Splits w) : Integral.HasSeparatingAction w := by
  obtain ⟨H, oH, o, F, d, low⟩ := many_states s w.length le_rfl
  obtain ⟨a,t,h⟩ := List.exists_cons_of_ne_nil hp.1
  refine ⟨H, oH, o, a, F, d.right,d.nil,d.mul,d.root,⟨[],t,h⟩,?_⟩
  intro g p q r t ep er eq
  have inj := (states_full F g w).mp (le_antisymm (states_bound F g w) (low g))
  have keep (l u : List A) (e : w = l ++ a::u) :
      l.length ∈ Set.Iio w.length ∧ w.take l.length = l := by
    rw [e,Set.mem_Iio,List.length_append,List.length_cons]
    exact ⟨by omega,by simp⟩
  obtain ⟨ip,tp⟩ := keep _ _ ep
  obtain ⟨ir,tr⟩ := keep _ _ er
  have len := inj ip ir (by simpa only [tp,tr])
  rw [← tp,← tr,len]

end Mono.Power.Lift
