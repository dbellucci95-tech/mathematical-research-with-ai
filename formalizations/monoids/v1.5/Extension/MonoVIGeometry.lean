import MonoConormal
import Mathlib.Topology.Algebra.MulAction
/-! Combinatorial and homological bridges for Corollary 9.
No topological realization or cellular approximation theorem is assumed here. -/
noncomputable section
namespace Integral.Geometry
open Mono Function LinearMap
universe u v w
variable {A : Type u} {x y : List A} {G : Type v} [Group G]

abbrev Vertex (x y : List A) := Presented x y × Presented x y

def label (z : Vertex x y) := z.1 * z.2

/-- All edge labels in any group, written in path order. -/
abbrev EdgeData (x y : List A) (G : Type v) := Presented x y → A → Presented x y → G

variable (f : EdgeData x y G)

inductive Route : Vertex x y → Vertex x y → G → Prop
  | stay (z) : Route z z 1
  | edge (p a q) : Route (p,word x y [a] * q) (p * word x y [a],q) (f p a q)
  | reverse {s t g} : Route s t g → Route t s g⁻¹
  | join {s t z g h} : Route s t g → Route t z h → Route s z (g*h)

theorem route_invariant {s t : Vertex x y} {g : G} (h : Route f s t g) :
    label s = label t := by
  induction h with
  | stay => rfl
  | edge => exact (mul_assoc _ _ _).symm
  | reverse _ ih => exact ih.symm
  | join _ _ i j => exact i.trans j

def path (p q : Presented x y) : List A → G
  | [] => 1
  | a::w => f p a (word x y w * q) * path (p * word x y [a]) q w

theorem cons_word (a : A) (w : List A) :
    word x y (a::w) = word x y [a] * word x y w := rfl

theorem empty_word : word x y [] = 1 := rfl

theorem path_route (p q : Presented x y) (w : List A) :
    Route f (p,word x y w * q) (p * word x y w,q) (path f p q w) := by
  induction w generalizing p with
  | nil => simp only [path,empty_word,one_mul,mul_one]; exact .stay _
  | cons a w ih =>
    rw [path,cons_word, mul_assoc]
    have h := (Route.edge (f:=f) p a (word x y w * q)).join (ih (p * word x y [a]))
    simpa only [mul_assoc] using h

/-- The component label is complete, including at the identity and at
noncancellative elements. Every vertex is reachable from (1,label). -/
theorem rooted (z : Vertex x y) : ∃ g, Route f (1,label z) z g := by
  obtain ⟨p,q⟩ := z
  obtain ⟨w,rfl⟩ := word_onto x y p
  refine ⟨path f 1 q w,?_⟩
  simpa only [label,one_mul] using path_route f 1 q w

theorem components (s t : Vertex x y) :
    (∃ g, Route f s t g) ↔ label s = label t := by
  constructor
  · rintro ⟨g,h⟩
    exact route_invariant f h
  · intro e
    obtain ⟨_,i⟩ := rooted f s
    obtain ⟨_,j⟩ := rooted f t
    rw [e] at i
    exact ⟨_,i.reverse.join j⟩

theorem path_append (p q : Presented x y) (u v : List A) :
    path f p q (u ++ v) = path f p (word x y v * q) u * path f (p * word x y u) q v := by
  induction u generalizing p with
  | nil => simp [path,empty_word]
  | cons a u ih =>
    simp only [List.cons_append,path,word_mul,cons_word (x:=x) (y:=y) a u,ih,mul_assoc]

/-- Every translate of the defining 2-cell has trivial boundary product. -/
def respects := ∀ p q, path f p q x = path f p q y

theorem congruent (h : respects f) {u v : List A} (r : Rel x y u v)
    (p q : Presented x y) : path f p q u = path f p q v := by
  induction r with
  | same => rfl
  | flip _ ih => exact ih.symm
  | chain _ _ i j => exact i.trans j
  | step l t =>
    have e : word x y x = word x y y := (word_eq x y).mpr
      (by simpa using Rel.step (x:=x) (y:=y) [] [])
    simp only [path_append,word_mul,e,h _ _]

def height (p q : Presented x y) := path f 1 q ((word_onto x y p).choose)

theorem height_word (h : respects f) (w : List A) (q : Presented x y) :
    height f (word x y w) q = path f 1 q w :=
  congruent f h ((word_eq x y).mp (word_onto x y (word x y w)).choose_spec) 1 q

theorem gradient (h : respects f) (p : Presented x y) (a : A) (q : Presented x y) :
    height f p (word x y [a]*q) * f p a q = height f (p * word x y [a]) q := by
  obtain ⟨w,rfl⟩ := word_onto x y p
  rw [←word_mul,height_word f h,height_word f h,path_append]
  simp [path,empty_word]

theorem route_product (h : respects f) {s t : Vertex x y} {g : G} (r : Route f s t g) :
    height f s.1 s.2 * g = height f t.1 t.2 := by
  induction r with
  | stay => exact mul_one _
  | edge => exact gradient f h _ _ _
  | reverse _ ih => rw [← ih,mul_inv_cancel_right]
  | join _ _ i j => rw [←mul_assoc,i,j]

/-- This tests every group including the fundamental group of a component
when the edge labels are obtained by whiskering with chosen vertex paths. -/
theorem loop_product (h : respects f) {z : Vertex x y} {g : G}
    (r : Route f z z g) : g = 1 := by
  exact mul_left_cancel ((route_product f h r).trans (mul_one _).symm)

end Integral.Geometry

namespace Integral.Geometry
open FPH Function LinearMap Finset
open scoped Classical
universe u v w
variable {K M : Type u} [Ring K] [AddCommGroup M] [Module K M]

/-- A partial cellular complex through dimension n+1 only. The hypotheses
on the boundary maps above degree n+1 are empty. -/
theorem finite_cycles (n : ℕ) (T : ℕ → Type u)
    [∀ j, AddCommGroup (T j)] [∀ j, Module K (T j)]
    (fin : ∀ j ≤ n+1, Module.Finite K (T j))
    (proj : ∀ j ≤ n+1, Module.Projective K (T j))
    (e : T 0 →ₗ[K] M) (d : ∀ j, T (j+1) →ₗ[K] T j)
    (onto : Surjective e) (base : ∀ a, e a = 0 ↔ ∃ z, d 0 z = a)
    (exactBelow : ∀ j < n, ∀ a, d j a = 0 ↔ ∃ z, d (j+1) z = a)
    (fp : FP K (n+2) M) : Module.Finite K (ker (d n)) := by
  have H (j : ℕ) (hj : j ≤ n) : FP K (n-j) (ker (d j)) := by
    induction j with
    | zero =>
      haveI := fin 0 (by omega)
      haveI := fin 1 (by omega)
      haveI := proj 0 (by omega)
      haveI := proj 1 (by omega)
      exact (two_shift e (d 0) onto base n).mp fp
    | succ j ih =>
      haveI := fin (j+1+1) (by omega)
      haveI := proj (j+1+1) (by omega)
      have b := exactBelow j hj
      have u := ih (by omega)
      rw [show n-j=n-(j+1)+1 by omega] at u
      have k := (shift _ (restrictOnto (d j) (d (j+1)) b) _).mp u
      have eq : ker (restrictKer (d j) (d (j+1)) b) = ker (d (j+1)) := by
        ext z
        exact ⟨fun h => congrArg Subtype.val (mem_ker.mp h),fun h => Subtype.ext (mem_ker.mp h)⟩
      rw [eq] at k
      exact k
  exact finite_of_fp (H n le_rfl)

variable {B C : Type u} {I : Type v}

def piece (tag : B → I) (i : I) (z : B →₀ ℤ) := z.filter (fun b => tag b = i)

def singleComponent (tag : B → I) (z : B →₀ ℤ) := ∃ i, ∀ b ∈ z.support, tag b = i

theorem pieces_sum (tag : B → I) (z : B →₀ ℤ) :
    ∑ i ∈ z.support.image tag, piece tag i z = z := by
  ext b
  simp only [Finsupp.finset_sum_apply,piece,Finsupp.filter_apply,sum_ite_eq]
  by_cases h : z b = 0
  · simp [h]
  · exact if_pos (mem_image_of_mem tag (Finsupp.mem_support_iff.mpr h))

/-- The projections need only commute with the differential. In particular
there is no assumption that a component is invariant under the ring action. -/
theorem split_generators [Module K (B →₀ ℤ)] [Module K (C →₀ ℤ)]
    (d : (B →₀ ℤ) →ₗ[K] (C →₀ ℤ)) (tag : B → I) (next : C → I)
    (locality : ∀ i z, d (piece tag i z) = piece next i (d z))
    (finite : Module.Finite K (ker d)) :
    ∃ T : Finset (B →₀ ℤ), (∀ z ∈ T, singleComponent tag z) ∧
        Submodule.span K (T : Set (B →₀ ℤ)) = ker d := by
  obtain ⟨S,hS⟩ := Module.Finite.iff_fg.mp finite
  let T := S.biUnion fun z => (z.support.image tag).image (fun i => piece tag i z)
  have good (z : B →₀ ℤ) (hz : z ∈ T) : singleComponent tag z ∧ z ∈ ker d := by
    obtain ⟨u,hu,h⟩ := mem_biUnion.mp hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have hu' : u ∈ ker d := by rw [← hS]; exact Submodule.subset_span hu
    refine ⟨⟨i,fun b hb => (mem_filter.mp hb).2⟩,?_⟩
    rw [mem_ker,locality,mem_ker.mp hu',piece,Finsupp.filter_zero]
  refine ⟨T,fun z hz => (good z hz).1,le_antisymm
    (Submodule.span_le.mpr (fun z hz => (good z hz).2)) ?_⟩
  rw [←hS]
  refine Submodule.span_le.mpr ?_
  intro z hz
  rw [←pieces_sum tag z]
  exact Submodule.sum_mem _ (fun i hi => Submodule.subset_span
    (mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ hi⟩))

end Integral.Geometry

namespace Integral.Geometry
open Mono Function LinearMap
open scoped Classical
universe u v w
variable {A : Type u} (x y : List A)

/-- Translation on the two-sided vertices is left multiplication on the
enveloping monoid after reversing the second coordinate. -/
def translate (s : Pairs x y) (z : Vertex x y) : Vertex x y :=
  (s.1 * z.1,z.2 * s.2.unop)

theorem action (a b : Pairs x y) (z : Vertex x y) :
    translate x y (a*b) z = translate x y a (translate x y b z) := by
  simp [translate,mul_assoc]

theorem label_action (a : Pairs x y) (z : Vertex x y) :
    label (translate x y a z) = a.1 * label z * a.2.unop := by
  simp [translate,label,mul_assoc]

theorem vertex_augmentation (s t : List A) :
    eps x y (basic x y (s,PUnit.unit,t)) = basisWord x y (s++t) := by
  obtain ⟨he,_⟩ := presentation_prefix x y
  exact induced_aug he (.gen (s,PUnit.unit,t))

theorem edge_boundary (s t : List A) (a : A) :
    boundary x y (basic x y (s,a,t)) =
      basic x y (s++[a],PUnit.unit,t) - basic x y (s,PUnit.unit,a::t) := by
  obtain ⟨_,hd,_⟩ := presentation_prefix x y
  rw [sub_eq_add_neg]
  exact induced_bi hd (.gen (s,a,t))

theorem disk_boundary (s t : List A) :
    relation x y (basic x y (s,PUnit.unit,t)) =
      val (basic x y) (Mono.path s x t) - val (basic x y) (Mono.path s y t) := by
  obtain ⟨_,_,hf,_⟩ := presentation_prefix x y
  rw [sub_eq_add_neg]
  exact induced_bi hf (.gen (s,PUnit.unit,t))

/-- The actual top cycles in the presentation chain complex require
precisely FP3 for finite generation, with domain the regular bimodule. -/
theorem presentation_cycles (ha : Listed A) :
    FPH.FP (E x y) 3 (R x y) ↔ Module.Finite (E x y) (ker (relation x y)) := by
  rw [finite_shift x y ha 1, FPH.shift _ (FPH.restrictOnto _ _ (boundary_exact x y)) 0]
  have eq : ker (FPH.restrictKer _ _ (boundary_exact x y)) = ker (relation x y) := by
    ext z
    exact ⟨fun h => congrArg Subtype.val (mem_ker.mp h),fun h => Subtype.ext (mem_ker.mp h)⟩
  rw [eq,FPH.FP]

theorem presentation_of_ordinary (ha : Listed A) (h : Ordinary x y) :
    Module.Finite (E x y) (ker (relation x y)) :=
  (presentation_cycles x y ha).mp (h 3)

variable {K B C : Type u} [Ring K] [Module K (B →₀ ℤ)] [Module K (C →₀ ℤ)]
    {I : Type v} {Ω : Type w}

/-- Given a realization on individual components, finite generation yields
a finite choice of attaching data and an exact new boundary. Neither the
realization map nor the claim that these are cellular chains is implicit. -/
theorem finite_attachment (d : (B →₀ ℤ) →ₗ[K] (C →₀ ℤ))
    (tag : B → I) (next : C → I)
    (locality : ∀ i z, d (piece tag i z) = piece next i (d z))
    (finite : Module.Finite K (ker d))
    (realize : Ω → (B →₀ ℤ))
    (spherical : ∀ z, singleComponent tag z → d z = 0 → ∃ w, realize w = z) :
    ∃ T : Finset (B →₀ ℤ), ∃ g : T → Ω,
      LinearMap.range (Finsupp.linearCombination K (fun t => realize (g t))) = ker d := by
  obtain ⟨T,hom,span⟩ := split_generators d tag next locality finite
  have H (t : T) : ∃ w, realize w = t.val := by
    apply spherical _ (hom t.val t.property)
    rw [←mem_ker,←span]
    exact Submodule.subset_span t.property
  choose g hg using H
  refine ⟨T,g,?_⟩
  have e : Set.range (fun t : T => realize (g t)) = (T : Set (B →₀ ℤ)) := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      simp only [hg]
      exact t.property
    · intro hz
      exact ⟨⟨z,hz⟩,hg _⟩
  rw [Finsupp.range_linearCombination,e,span]

end Integral.Geometry

namespace Integral.Geometry
open LinearMap Function
open scoped Classical
universe u v w
variable {K B C : Type u} [Ring K] [Module K (B →₀ ℤ)] [Module K (C →₀ ℤ)]
    {I : Type v}

theorem piece_zsmul (tag : B → I) (i : I) (a : ℤ) (z : B →₀ ℤ) :
    piece tag i (a • z) = a • piece tag i z := by
  ext b
  simp only [piece,Finsupp.filter_apply,Finsupp.smul_apply]
  split <;> simp

/-- Component preservation on individual cellular incidence numbers suffices.
The projection to a component is an additive operation only. -/
theorem locality_of_incidence (d : (B →₀ ℤ) →ₗ[K] (C →₀ ℤ)) (tag : B → I) (next : C → I)
    (incidence : ∀ b c, d (Finsupp.single b 1) c ≠ 0 → next c = tag b)
    (i : I) (z : B →₀ ℤ) : d (piece tag i z) = piece next i (d z) := by
  have H (b : B) : d (piece tag i (Finsupp.single b 1)) =
      piece next i (d (Finsupp.single b 1)) := by
    by_cases h : tag b = i
    · rw [piece,Finsupp.filter_single_of_pos (fun z => tag z = i) h,piece]
      exact ((Finsupp.filter_eq_self_iff _ _).mpr
        (fun c e => (incidence b c e).trans h)).symm
    rw [piece,Finsupp.filter_single_of_neg (fun z => tag z = i) h,map_zero,piece]
    exact ((Finsupp.filter_eq_zero_iff _ _).mpr fun c e =>
      Classical.byContradiction fun active => h ((incidence b c active).symm.trans e)).symm
  induction z using Finsupp.induction_linear with
  | zero => simp [piece,Finsupp.filter_zero]
  | add z t p q =>
    simp only [piece,Finsupp.filter_add,map_add] at p q ⊢
    rw [p,q]
  | single b a =>
    have e : Finsupp.single b a = a • Finsupp.single b (1:ℤ) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [e,piece_zsmul,map_zsmul,map_zsmul,piece_zsmul,H]

/-- At stage k=n+1 we need only FP(k+1), exactness below k, cellular
incidence confined to components, and spherical realization in one component.
The conclusion is a finite family and an exact new boundary over the actual
integral enveloping ring. No statement about topological spaces is encoded. -/
theorem attachment_step {A : Type u} (x y : List A) (n : ℕ)
    (fp : FPH.FP (E x y) (n+2) (R x y))
    (Cells : ℕ → Type u) [∀ j, Module (E x y) (Cells j →₀ ℤ)]
    (fin : ∀ j ≤ n+1, Module.Finite (E x y) (Cells j →₀ ℤ))
    (proj : ∀ j ≤ n+1, Module.Projective (E x y) (Cells j →₀ ℤ))
    (e : (Cells 0 →₀ ℤ) →ₗ[E x y] R x y)
    (d : ∀ j, (Cells (j+1) →₀ ℤ) →ₗ[E x y] (Cells j →₀ ℤ))
    (onto : Surjective e) (base : ∀ a, e a = 0 ↔ ∃ z, d 0 z = a)
    (exactBelow : ∀ j < n, ∀ a, d j a = 0 ↔ ∃ z, d (j+1) z = a)
    (tag : ∀ j, Cells j → Presented x y)
    (incidence : ∀ b c, d n (Finsupp.single b 1) c ≠ 0 → tag n c = tag (n+1) b)
    {Ω : Type v} (realize : Ω → (Cells (n+1) →₀ ℤ))
    (spherical : ∀ z, singleComponent (tag (n+1)) z → d n z = 0 → ∃ w, realize w = z) :
    ∃ T : Finset (Cells (n+1) →₀ ℤ), ∃ g : T → Ω,
      LinearMap.range (Finsupp.linearCombination (E x y) (fun t => realize (g t))) = ker (d n) :=
  finite_attachment (d n) (tag (n+1)) (tag n)
    (locality_of_incidence _ _ _ incidence)
    (finite_cycles n (fun j => Cells j →₀ ℤ) fin proj e d onto base exactBelow fp)
    realize spherical

end Integral.Geometry

namespace Integral.Geometry
universe u v w

/-- Continuous extension of a boundary map on one generator to all
translates of that generator. The monoid need not act by homeomorphisms. -/
theorem free_extension {P : Type u} [Monoid P] [TopologicalSpace P]
    {X : Type v} [TopologicalSpace X] [MulAction P X] [ContinuousSMul P X]
    {S : Type w} [TopologicalSpace S] (f : S → X) (h : Continuous f) :
    ∃! F : P × S → X, Continuous F ∧
      (∀ p q s, F (p*q,s) = p • F (q,s)) ∧ ∀ s, F (1,s) = f s := by
  refine ⟨fun z => z.1 • f z.2,⟨continuous_fst.smul (h.comp continuous_snd),
    fun p q s => mul_smul p q (f s),fun s => one_smul P (f s)⟩,?_⟩
  rintro F ⟨_,act,base⟩
  funext z
  simpa only [mul_one,base] using act z.1 1 z.2

/-- Freeness on points in the sense of a coproduct of regular enveloping
sets is incompatible with a discrete equivariant inverse in this example. -/
abbrev Double := Presented [(),()] []

theorem parity {u v : List Unit} (h : Mono.Rel [(),()] [] u v) :
    u.length % 2 = v.length % 2 := by
  induction h with
  | same => rfl
  | step l t => simp only [List.length_append,List.length_cons,List.length_nil]; omega
  | flip _ ih => exact ih.symm
  | chain _ _ i j => exact i.trans j

/-- A one-generator one-relator example, a^2=1. There cannot be a map
from the discrete regular biset to any free enveloping set which preserves
the two actions. The conclusion about contractible components is weaker. -/
theorem no_discrete_inverse (Ω : Type u) :
    ¬ ∃ F : Double → Pairs [(),()] [] × Ω,
      ∀ a b m : Double, F (a*m*b) =
        ((a,MulOpposite.op b) * (F m).1,(F m).2) := by
  rintro ⟨F,e⟩
  let a := word [(),()] [] [()]
  have invol : a*a = 1 := by
    change word [(),()] [] [(),()] = word [(),()] [] []
    apply (word_eq _ _).mpr
    simpa using Mono.Rel.step (x:=[(),()]) (y:=[]) [] []
  have h := e a a 1
  rw [mul_one,invol] at h
  have fixed : (F 1).1.1 = a * (F 1).1.1 := congrArg (fun z => z.1.1) h
  obtain ⟨u,hu⟩ := word_onto [(),()] [] (F 1).1.1
  rw [←hu] at fixed
  have bad := parity ((word_eq [(),()] [] (v:=u) (w:=()::u)).mp fixed)
  simp only [List.length_cons] at bad
  omega

end Integral.Geometry
