import MonoDifferential
noncomputable section
namespace Integral
open Mono Function MulOpposite
universe u
variable {A : Type u} {x y r : List A}

abbrev atPair (x y : List A) (p : List A × List A) := outer x y p.1 p.2
theorem pair_iff (z t : Lin (List A × List A)) :
    EqLin (PairRel x y) z t ↔ val (atPair x y) z = val (atPair x y) t := by
  constructor
  · intro h
    apply Finsupp.ext
    intro w
    let l : E x y →+ ℤ := Finsupp.applyAddHom w
    change l _ = l _
    rw [eval_val,eval_val]
    refine h _ ?_
    intro i j h
    simp only [atPair,outer,pair,(word_eq x y).mpr h.1,(word_eq x y).mpr h.2]
  · intro h g hg
    choose s hs using word_onto x y
    let f : E x y →+ ℤ := Finsupp.liftAddHom
      (fun p : Pairs x y => AddMonoidHom.mulRight (g (s p.1,s p.2.unop)))
    have e : (fun i => f (atPair x y i)) = g := by
      funext a
      change Finsupp.liftAddHom _ (Finsupp.single (pair x y a.1 a.2) (1:ℤ)) = _
      rw [Finsupp.liftAddHom_apply_single]
      change 1 * g (s (word x y a.1),s (word x y a.2)) = _
      rw [one_mul]
      exact hg _ _ ⟨(word_eq x y).mp (hs _),(word_eq x y).mp (hs _)⟩
    have hh := congrArg f h
    rw [eval_val,eval_val,e] at hh
    exact hh

def push (s t : List A) (z : Box x y r) : Box x y r where
  a := s ++ z.a
  c := s ++ z.c
  b := z.b ++ t
  d := z.d ++ t
  left := by simpa only [List.append_assoc] using rel_product (.same s) z.left
  right := by simpa only [List.append_assoc] using rel_product z.right (.same t)

def T (z : Lin (Box x y r)) := val (atPair x y) (z.bind outerGen)
def F (z : Lin (Box x y r)) := val mon (z.bind alphaGen)
def pushSum (s t : List A) (z : Lin (Box x y r)) := z.bind fun i => .gen (push s t i)

theorem T_zero (hr : Unbordered r) (hc : Common r x y) (z : Lin (Box x y r)) :
    D x y (F z) = 0 ↔ T z = 0 := by
  have H := alpha_exact hr hc z
  unfold F T
  rw [D_zero _ _ _ ((ideal_iff _ _ _).mp H.1),← square_iff,H.2,pair_iff]
  rfl

theorem outer_mul (x y s t u v : List A) :
    outer x y s t * outer x y u v = outer x y (s++u) (v++t) := by
  unfold outer
  rw [← map_mul]
  rfl

theorem T_push (s t : List A) (z : Lin (Box x y r)) :
    T (pushSum s t z) = outer x y s t * T z := by
  induction z with
  | zero => exact (mul_zero _).symm
  | add a b i j => exact (congrArg₂ (· + ·) i j).trans (mul_add _ _ _).symm
  | neg a i => exact (congrArg Neg.neg i).trans (mul_neg _ _).symm
  | gen i =>
    simp only [T,pushSum,push,outerGen,rect,Lin.bind,Lin.sub,val,atPair,mul_add,mul_neg,outer_mul]

theorem F_push (s t : List A) (z : Lin (Box x y r)) :
    F (pushSum s t z) = mon s * F z * mon t := by
  induction z with
  | zero => change (0 : S A) = mon s * 0 * mon t; simp
  | add a b i j =>
    change F (pushSum s t a) + F (pushSum s t b) = mon s * (F a + F b) * mon t
    rw [i,j,mul_add,add_mul]
  | neg a i =>
    change -F (pushSum s t a) = mon s * (-F a) * mon t
    rw [i,mul_neg,neg_mul]
  | gen i =>
    simp only [F,pushSum,push,alphaGen,rect,Lin.bind,Lin.sub,val,mul_add,mul_neg,add_mul,neg_mul,
      mon_mul,mul_assoc]

def graphs (x y r : List A) : AddSubgroup (E x y × Free x y A) where
  carrier := {u | ∃ z : Lin (Box x y r), T z = u.1 ∧ D x y (F z) = u.2}
  zero_mem' := ⟨.zero,rfl,map_zero _⟩
  add_mem' := by
    rintro u v ⟨a,ha,ia⟩ ⟨b,hb,ib⟩
    exact ⟨.add a b,congrArg₂ (· + ·) ha hb,(map_add _ (F a) (F b)).trans (congrArg₂ (· + ·) ia ib)⟩
  neg_mem' := by
    rintro u ⟨a,ha,ia⟩
    exact ⟨.neg a,congrArg Neg.neg ha,(map_neg _ (F a)).trans (congrArg Neg.neg ia)⟩

theorem span_outer (P : E x y → Prop) (hz : P 0)
    (ha : ∀ a b, P a → P b → P (a+b)) (hn : ∀ a, P a → P (-a))
    (hg : ∀ s t, P (outer x y s t)) (u) : P u := by
  induction u using Finsupp.induction_linear with
  | zero => exact hz
  | add a b i j => exact ha _ _ i j
  | single e n =>
    obtain ⟨a,b,rfl⟩ := pair_surj x y e
    obtain ⟨z,h⟩ := scale_val (fun _ : PUnit.{u+1} => outer x y a b) PUnit.unit n
    change val _ _ = n • Finsupp.single (pair x y a b) (1:ℤ) at h
    rw [Finsupp.smul_single,smul_eq_mul,mul_one] at h
    rw [← h]
    clear h
    induction z with
    | zero => exact hz
    | gen => exact hg a b
    | add _ _ i j => exact ha _ _ i j
    | neg _ i => exact hn _ i

def G (x y r : List A) : Submodule (E x y) (E x y × Free x y A) where
  __ := graphs x y r
  smul_mem' := by
    intro c u hu
    apply span_outer (fun a => a • u ∈ graphs x y r) _ _ _ _ c
    · rw [zero_smul]; exact (graphs x y r).zero_mem
    · intro a b i j; rw [add_smul]; exact (graphs x y r).add_mem i j
    · intro a i; rw [show (-a) • u = -(a • u) from neg_smul a u]; exact (graphs x y r).neg_mem i
    · intro a b
      obtain ⟨z,ht,hf⟩ := hu
      refine ⟨pushSum a b z,?_,?_⟩
      · rw [T_push,ht]; rfl
      · rw [F_push,D_context x y a b (F z) ((ideal_iff _ _ _).mp (alpha_ideal _)),hf]; rfl
end Integral
