import MonoVBridge

/-! A coordinate criterion for a free inner module. The right multiplication
action on the principal ideal is represented by lifts in the outer ring.
The lifts need not define a ring homomorphism on the entire outer ring. -/
noncomputable section
namespace Integral.Chart
open Finsupp Function Induced
universe u

variable {B K I X T : Type u} [Ring B] [Ring K]

/-- Endomorphisms from left multiplication, in the coordinates of the basis. -/
def action {U : Type u} [AddCommGroup U] [Module B U]
    (e : (I →₀ K) ≃+ U) : B →+* Module.End ℤ (I →₀ K) :=
  e.symm.toIntLinearEquiv.conjRingEquiv.toRingHom.comp
    (Algebra.lsmul ℤ ℤ U (A:=B)).toRingHom

theorem action_apply {U : Type u} [AddCommGroup U] [Module B U]
    (e : (I →₀ K) ≃+ U) (b : B) (x) : action e b x = e.symm (b • e x) := rfl

abbrev image (a : B) := LinearMap.range (multR a)

structure FreeImage (a : B) (K I : Type u) [Ring K] where
  iso : (I →₀ K) ≃+ image a
  lift : ∀ k, ∃ t : B, ∀ x, (iso (term x k)).val = (iso x).val * t

variable {a : B} (d : FreeImage a K I)

def FreeImage.frame : Induced.Frame B K I where
  act := action d.iso
  comm := by
    intro b x k
    obtain ⟨t,ht⟩ := d.lift k
    apply d.iso.injective
    apply Subtype.ext
    rw [action_apply,d.iso.apply_symm_apply,ht,action_apply,d.iso.apply_symm_apply]
    change b * _ = b * _ * t
    rw [ht,mul_assoc]

theorem induced_regular (g : Induced.Frame B K I) (b : B) (x : I →₀ K) :
    Induced.induced g b x = g.act b x := by
  have h := induced_term g b x (1:K)
  simpa only [right_one] using h

/-- This equivalence has the B-linear structure required by Comparison. -/
def FreeImage.regular : Tensor d.frame K ≃ₗ[B] image a where
  __ := d.iso
  map_smul' := by
    intro b x
    change d.iso (Induced.induced d.frame b x) = b • d.iso x
    rw [induced_regular]
    exact d.iso.apply_symm_apply _

def pack (I T : Type u) : (I →₀ T →₀ ℤ) →+ (I × T →₀ ℤ) where
  toFun := Finsupp.uncurry
  map_zero' := by ext ⟨i,t⟩; rw [Finsupp.uncurry_apply_pair]; rfl
  map_add' := by
    intro x y
    ext ⟨i,t⟩
    simp only [Finsupp.uncurry_apply_pair,add_apply]

theorem pack_injective : Injective (pack I T) := by
  intro f g h
  ext i t
  change f.uncurry = g.uncurry at h
  simpa only [Finsupp.uncurry_apply_pair] using congrArg (fun z : I × T →₀ ℤ => z (i,t)) h

theorem pack_single (i : I) (t : T) : pack I T (single i (single t 1)) = single (i,t) 1 := by
  classical
  ext ⟨j,s⟩
  change Finsupp.uncurry _ _ = _
  rw [Finsupp.uncurry_apply_pair]
  by_cases e : i = j
  · subst j
    simp [Finsupp.single_apply]
  · simp [Finsupp.single_apply,e]

structure System (B : Type u) [Ring B] (X : Type u) where
  basis : B ≃+ (X →₀ ℤ)

def System.g (e : System B X) (x : X) := e.basis.symm (single x 1)

theorem System.generate (e : System B X) (P : B → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ (z : ℤ) x, P x → P (z • x))
    (hg : ∀ x, P (e.g x)) (x : B) : P x := by
  obtain ⟨z,rfl⟩ := e.basis.symm.surjective x
  induction z using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add x y i j => rw [map_add]; exact ha _ _ i j
  | single i n =>
    have h := hs n _ (hg i)
    unfold System.g at h
    simpa only [← map_zsmul,Finsupp.smul_single,smul_eq_mul,mul_one] using h

variable (b : System B X) (k : System K T) (c : I × T → X)

def embedding : (I →₀ K) →+ B :=
  b.basis.symm.toAddMonoidHom.comp
    ((Finsupp.lmapDomain ℤ ℤ c).toAddMonoidHom.comp
      ((pack I T).comp (mapRange.addEquiv k.basis).toAddMonoidHom))

theorem embedding_injective (h : Injective c) : Injective (embedding b k c) :=
  b.basis.symm.injective.comp ((Finsupp.mapDomain_injective h).comp
    (pack_injective.comp (mapRange.addEquiv k.basis).injective))

theorem embedding_single (i : I) (t : T) :
    embedding b k c (single i (k.g t)) = b.g (c (i,t)) := by
  have hs : (mapRange.addEquiv k.basis (α:=I)) (single i (k.g t)) =
      single i (single t 1) := by
    change mapRange k.basis (map_zero k.basis) _ = _
    rw [mapRange_single]
    exact congrArg (single i) (k.basis.apply_symm_apply _)
  change b.basis.symm (mapDomain c (pack I T (mapRange.addEquiv k.basis _))) = _
  rw [hs,pack_single,mapDomain_single]
  rfl

theorem System.generate2 (P : (I →₀ K) → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ (z : ℤ) x, P x → P (z • x))
    (hg : ∀ i t, P (single i (k.g t))) (x : I →₀ K) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact hz
  | add _ _ i j => exact ha _ _ i j
  | single i m =>
    refine k.generate (fun z => P (single i z)) ?_ ?_ ?_ (hg i) m
    · simpa only [single_zero]
    · intro a b l r
      rw [single_add]
      exact ha _ _ l r
    · intro z t ht
      rw [← Finsupp.smul_single]
      exact hs z _ ht

theorem embedding_mem (h : ∀ i t, b.g (c (i,t)) ∈ image a)
    (x : I →₀ K) : embedding b k c x ∈ image a := by
  refine k.generate2 (fun z => embedding b k c z ∈ image a) ?_ ?_ ?_ ?_ x
  · dsimp only; rw [map_zero]; exact (image a).zero_mem
  · intro l r i j
    rw [map_add]
    exact (image a).add_mem i j
  · intro n t i
    rw [map_zsmul]
    exact (image a).toAddSubgroup.zsmul_mem i n
  · intro i t
    rw [embedding_single]
    exact h i t

theorem embedding_hits (h : ∀ z, ∃ i t, b.g z * a = b.g (c (i,t)))
    (y : B) : ∃ v, embedding b k c v = y * a := by
  refine b.generate (fun z => ∃ v, embedding b k c v = z*a) ?_ ?_ ?_ ?_ y
  · exact ⟨0,by rw [map_zero,zero_mul]⟩
  · rintro l r ⟨u,i⟩ ⟨v,j⟩
    exact ⟨u+v,by rw [map_add,i,j,add_mul]⟩
  · rintro n l ⟨u,i⟩
    exact ⟨n • u,by rw [map_zsmul,i,smul_mul_assoc]⟩
  · intro z
    obtain ⟨i,t,e⟩ := h z
    exact ⟨single i (k.g t),(embedding_single _ _ _ _ _).trans e.symm⟩

theorem embedding_right
    (hl : ∀ t, ∃ s : B, ∀ i u,
      embedding b k c (single i (k.g u * k.g t)) = b.g (c (i,u)) * s)
    (z : K) : ∃ w : B, ∀ x, embedding b k c (term x z) = embedding b k c x * w := by
  refine k.generate (fun t => ∃ w : B, ∀ x, embedding b k c (term x t) = embedding b k c x * w)
    ?_ ?_ ?_ ?_ z
  · exact ⟨0,fun x => by rw [map_zero,map_zero,mul_zero]⟩
  · rintro l r ⟨u,h⟩ ⟨v,g⟩
    exact ⟨u+v,fun x => by rw [map_add,map_add,h,g,mul_add]⟩
  · rintro n l ⟨u,h⟩
    exact ⟨n • u,fun x => by rw [map_zsmul,map_zsmul,h,mul_smul_comm]⟩
  · intro t
    obtain ⟨w,hw⟩ := hl t
    refine ⟨w,fun x => ?_⟩
    refine k.generate2 (fun z => embedding b k c (term z (k.g t)) = embedding b k c z * w)
      ?_ ?_ ?_ ?_ x
    · dsimp only; rw [term_zero,map_zero,zero_mul]
    · intro l r h g
      rw [term_add,map_add,h,g,map_add,add_mul]
    · intro n m h
      have e : term (n • m) (k.g t) = n • term m (k.g t) := by
        ext i
        change (n • m i) * k.g t = n • (m i * k.g t)
        rw [smul_mul_assoc]
      rw [e,map_zsmul,h,map_zsmul,smul_mul_assoc]
    · intro i u
      rw [term_single,smul_eq_mul,embedding_single b k c i u]
      exact hw i u

/-- Monomial coordinate check for a principal ideal in an integral monoid ring. -/
theorem chart (inj : Injective c)
    (hm : ∀ i t, b.g (c (i,t)) ∈ image a)
    (ho : ∀ z, ∃ i t, b.g z * a = b.g (c (i,t)))
    (hl : ∀ t, ∃ s : B, ∀ i u,
      embedding b k c (single i (k.g u * k.g t)) = b.g (c (i,u)) * s) :
    ∃ d : FreeImage a K I, ∀ i t, (d.iso (single i (k.g t))).val = b.g (c (i,t)) := by
  let f : (I →₀ K) →+ image a :=
    (embedding b k c).codRestrict (image a).toAddSubgroup (embedding_mem b k c hm)
  have bij : Bijective f := by
    refine ⟨fun _ _ h => embedding_injective b k c inj (congrArg Subtype.val h),?_⟩
    rintro ⟨_,y,rfl⟩
    obtain ⟨v,hv⟩ := embedding_hits b k c ho y
    exact ⟨v,Subtype.ext hv⟩
  exact ⟨⟨AddEquiv.ofBijective f bij,embedding_right b k c hl⟩,embedding_single _ _ _⟩

end Integral.Chart
