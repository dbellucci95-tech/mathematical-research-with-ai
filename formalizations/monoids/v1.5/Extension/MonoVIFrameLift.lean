import MonoVIFrameCyclic
noncomputable section
namespace Integral.Chart
open Mono Function Finsupp Induced
universe u

variable {B K X T I L M : Type u} [Ring B] [Ring K] [AddCommGroup M] [Module K M]
  {a : B} (d : FreeImage a K I) (b : System B X) (k : System K T)
  (c : (I × L) × T → X)

def flatten (I L K : Type u) [Ring K] : (I →₀ L →₀ K) →+ (I × L →₀ K) where
  toFun := Finsupp.uncurry
  map_zero' := by ext ⟨i,t⟩; rw [Finsupp.uncurry_apply_pair]; rfl
  map_add' := by
    intro x y
    ext ⟨i,t⟩
    simp only [Finsupp.uncurry_apply_pair,add_apply]

theorem flatten_injective : Injective (flatten I L K) := by
  intro f g h
  ext i t
  change f.uncurry = g.uncurry at h
  simpa only [Finsupp.uncurry_apply_pair] using congrArg (fun z : I × L →₀ K => z (i,t)) h

theorem flatten_single (i : I) (t : L) (u : K) :
    flatten I L K (single i (single t u)) = single (i,t) u := by
  classical
  ext ⟨j,s⟩
  change Finsupp.uncurry _ _ = _
  rw [Finsupp.uncurry_apply_pair]
  by_cases e : i = j
  · subst j
    simp [Finsupp.single_apply]
  · simp [Finsupp.single_apply,e]

def marked : (I →₀ L →₀ K) →+ B := (embedding b k c).comp (flatten I L K)
theorem marked_inj (h : Injective c) : Injective (marked b k c) :=
  (embedding_injective b k c h).comp flatten_injective

theorem marked_single (i : I) (l : L) (z : T) :
    marked b k c (single i (single l (k.g z))) = b.g (c ((i,l),z)) := by
  unfold marked
  rw [AddMonoidHom.comp_apply,flatten_single,embedding_single]

theorem marked_eval (v : L →₀ K) (w : B) (h : ∀ i t,
    marked b k c (single i (k.g t • v)) = (d.iso (single i (k.g t))).val * w)
    (x : I →₀ K) : marked b k c (term x v) = (d.iso x).val * w := by
  refine k.generate2 (fun z => marked b k c (term z v) = (d.iso z).val * w) ?_ ?_ ?_ ?_ x
  · dsimp only; rw [term_zero,map_zero,map_zero,Submodule.coe_zero,zero_mul]
  · intro l r i j
    rw [term_add,map_add,map_add,Submodule.coe_add,i,j,add_mul]
  · intro n t i
    have H : term (n • t) v = n • term t v := Finsupp.ext (fun j => smul_assoc n (t j) v)
    rw [H,map_zsmul,map_zsmul,i]
    exact (smul_mul_assoc n (d.iso t).val w).symm
  · intro i t
    rw [term_single]
    exact h i t

theorem compare_ann [Nonempty I] (hc : Injective c)
    (g : K →ₗ[K] M) (hg : Surjective g) (v : L →₀ K) (w : B)
    (ht : ∀ z, g z = 0 ↔ z • v = 0)
    (h : ∀ i t, marked b k c (single i (k.g t • v)) = (d.iso (single i (k.g t))).val * w)
    (ha : ∀ z : B, z * a = 0 ↔ ∃ k, k * (a*w) = z) :
    Comparison B K (image a) M (LinearMap.ker (multR a)) := by
  have E : image (a*w) = LinearMap.ker (multR a) :=
    Submodule.ext (fun z => (ha z).symm)
  let e := LinearEquiv.ofEq _ _ E
  let l := e.toLinearMap.comp (multR (a*w)).rangeRestrict
  have hl : Surjective l := by
    intro z
    obtain ⟨⟨_,u,rfl⟩,rfl⟩ := e.surjective z
    exact ⟨u,rfl⟩
  refine ⟨I,inferInstance,d.frame,⟨d.regular⟩,compare d g hg l hl ?_⟩
  intro z
  let x := d.iso.symm ((multR a).rangeRestrict z)
  have he : l z = 0 ↔ z * (a*w) = 0 := Subtype.ext_iff
  have hv : marked b k c (term x v) = z * (a*w) := by
    rw [marked_eval d b k c v w h]
    unfold x
    rw [d.iso.apply_symm_apply,← mul_assoc]
    rfl
  rw [he,← hv,map_eq_zero_iff _ (marked_inj b k c hc)]
  change term x v = 0 ↔ mapRange g (map_zero g) x = 0
  exact ⟨fun h => Finsupp.ext (fun i => (ht _).mpr (congrArg (fun v => v i) h)),
    fun h => Finsupp.ext (fun i => (ht _).mp (congrArg (fun v => v i) h))⟩

end Integral.Chart
