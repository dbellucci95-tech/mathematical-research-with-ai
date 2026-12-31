import MonoEnvelope
noncomputable section
namespace Integral
open Mono MulOpposite Function
universe u
variable {A B C T U M N : Type u} [AddCommGroup M] [AddCommGroup N]
def val (g : T → M) : Lin T → M
  | .zero => 0
  | .gen a => g a
  | .add a b => val g a + val g b
  | .neg a => -val g a
theorem map_val (g : T → M) (f : M →+ N) (z : Lin T) :
    f (val g z) = val (fun i => f (g i)) z := by
  induction z <;> simp [val, *]
theorem eval_val (g : T → M) (f : M →+ ℤ) (z : Lin T) :
    f (val g z) = z.eval (fun i => f (g i)) := by
  induction z <;> simp [val,Lin.eval, *]
theorem bind_val (d : T → Lin U) (g : U → M) (z : Lin T) :
    val g (z.bind d) = val (fun i => val g (d i)) z := by
  induction z <;> simp [val,Lin.bind, *]

theorem scale_val (g : T → M) (i : T) (n : ℤ) : ∃ z, val g z = n • g i := by
  induction n using Int.induction_on with
  | hz => exact ⟨.zero,by simp [val]⟩
  | hp n ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨.add x (.gen i),by simp [val,hx,add_smul]⟩
  | hn n ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨.add x (.neg (.gen i)),by simp [val,hx,sub_smul,sub_eq_add_neg,add_smul]⟩

variable (x y : List A)
theorem pair_surj (p : Pairs x y) : ∃ s t, pair x y s t = p := by
  obtain ⟨s,h⟩ := word_onto x y p.1
  obtain ⟨t,k⟩ := word_onto x y p.2.unop
  exact ⟨s,t,Prod.ext h (congrArg op k)⟩

theorem word_surj : Surjective (val (basisWord x y)) := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨.zero,rfl⟩
  | add v w hv hw =>
    obtain ⟨a,rfl⟩ := hv
    obtain ⟨b,rfl⟩ := hw
    exact ⟨.add a b,rfl⟩
  | single a n =>
    obtain ⟨s,rfl⟩ := word_onto x y a
    obtain ⟨z,h⟩ := scale_val (basisWord x y) s n
    refine ⟨z,h.trans ?_⟩
    change n • (Finsupp.single (word x y s) (1:ℤ)) = _
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]

theorem basic_surj : Surjective (val (basic x y (B:=B))) := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨.zero,rfl⟩
  | add v w hv hw =>
    obtain ⟨a,rfl⟩ := hv
    obtain ⟨b,rfl⟩ := hw
    exact ⟨.add a b,rfl⟩
  | single a w =>
    induction w using Finsupp.induction_linear with
    | zero => exact ⟨.zero,by simp [val]⟩
    | add z t hz ht =>
      obtain ⟨u,hu⟩ := hz
      obtain ⟨v,hv⟩ := ht
      exact ⟨.add u v,by rw [val,hu,hv,Finsupp.single_add]⟩
    | single e n =>
      obtain ⟨s,t,rfl⟩ := pair_surj x y e
      obtain ⟨z,h⟩ := scale_val (basic x y) (s,a,t) n
      refine ⟨z,h.trans ?_⟩
      change n • Finsupp.single a (Finsupp.single (pair x y s t) (1:ℤ)) = _
      rw [Finsupp.smul_single,Finsupp.smul_single,smul_eq_mul,mul_one]

theorem word_iff (z t : Lin (List A)) :
    EqLin (Rel x y) z t ↔ val (basisWord x y) z = val (basisWord x y) t := by
  constructor
  · intro h
    apply Finsupp.ext
    intro w
    let f : R x y →+ ℤ := Finsupp.applyAddHom w
    change f _ = f _
    rw [eval_val,eval_val]
    exact h _ (fun i j e => by unfold basisWord; rw [(word_eq x y).mpr e])
  · intro h g hg
    choose s hs using word_onto x y
    let f : R x y →+ ℤ := Finsupp.liftAddHom (fun w => AddMonoidHom.mulRight (g (s w)))
    have e : (fun i => f (basisWord x y i)) = g := by
      funext i
      change Finsupp.liftAddHom _ (Finsupp.single (word x y i) (1:ℤ)) = _
      rw [Finsupp.liftAddHom_apply_single]
      change 1 * g _ = _
      rw [one_mul]
      exact hg _ _ ((word_eq x y).mp (hs _))
    have hh := congrArg f h
    rw [eval_val,eval_val,e] at hh
    exact hh

theorem basic_iff (z t : Lin (Basis A B)) :
    EqLin (BasisRel x y) z t ↔ val (basic x y) z = val (basic x y) t := by
  constructor
  · intro h
    apply Finsupp.ext
    intro b
    apply Finsupp.ext
    intro w
    let l : E x y →+ ℤ := Finsupp.applyAddHom w
    let f : Free x y B →+ ℤ := l.comp (Finsupp.applyAddHom b)
    change f _ = f _
    rw [eval_val,eval_val]
    refine h _ ?_
    rintro ⟨s,a,t⟩ ⟨u,b,v⟩ ⟨l,m,r⟩
    change Rel x y s u at l
    change a = b at m
    change Rel x y t v at r
    simp only [basic,outer,pair,m,(word_eq x y).mpr l,(word_eq x y).mpr r]
  · intro h g hg
    choose s hs using word_onto x y
    let k (b : B) : E x y →+ ℤ := Finsupp.liftAddHom
      (fun p : Pairs x y => AddMonoidHom.mulRight (g (s p.1,b,s p.2.unop)))
    let f : Free x y B →+ ℤ := Finsupp.liftAddHom k
    have e : (fun i => f (basic x y i)) = g := by
      funext a
      rcases a with ⟨u,b,v⟩
      change Finsupp.liftAddHom k (Finsupp.single b (outer x y u v)) = _
      rw [Finsupp.liftAddHom_apply_single]
      unfold k
      change Finsupp.liftAddHom _ (Finsupp.single (pair x y u v) (1:ℤ)) = _
      rw [Finsupp.liftAddHom_apply_single]
      change 1 * g (s (word x y u),b,s (word x y v)) = _
      rw [one_mul]
      exact hg _ _ ⟨(word_eq x y).mp (hs _),rfl,(word_eq x y).mp (hs _)⟩
    have hh := congrArg f h
    rw [eval_val,eval_val,e] at hh
    exact hh
