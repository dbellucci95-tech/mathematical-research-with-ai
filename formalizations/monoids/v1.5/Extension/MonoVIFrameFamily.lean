import MonoidPaper.Compression

/-! Initial steps for an arbitrary finite list of relations and a possibly bordered common seal. -/
noncomputable section
namespace Integral.Family
open Mono
universe u

abbrev Rules (A : Type u) := List (List A × List A)
variable {A : Type u} (d : Rules A) (r : List A)

inductive Steps (d : Rules A) : List A → List A → Prop where
| same (w) : Steps d w w
| step {x y} : (x,y) ∈ d → ∀ u v, Steps d (u ++ x ++ v) (u ++ y ++ v)
| flip {x y} : Steps d x y → Steps d y x
| chain {x y z} : Steps d x y → Steps d y z → Steps d x z

open scoped Classical in
def prune : Rules A := d.filter (fun z => decide (z.1 ≠ z.2))

theorem mem_prune (z : List A × List A) : z ∈ prune d ↔ z ∈ d ∧ z.1 ≠ z.2 := by
  classical
  simp [prune]

theorem prune_iff (x y : List A) : Steps d x y ↔ Steps (prune d) x y := by
  constructor
  · intro h
    induction h with
    | same w => exact .same w
    | @step p q h u v =>
      by_cases e : p = q
      · subst q
        exact .same _
      exact .step ((mem_prune d _).mpr ⟨h,e⟩) u v
    | flip _ i => exact .flip i
    | chain _ _ i j => exact .chain i j
  · intro h
    induction h with
    | same w => exact .same w
    | step h u v => exact .step ((mem_prune d _).mp h).1 u v
    | flip _ i => exact .flip i
    | chain _ _ i j => exact .chain i j

theorem free (h : prune d = []) (x y : List A) : Steps d x y ↔ x = y := by
  rw [prune_iff,h]
  constructor
  · intro e
    induction e with
    | same w => rfl
    | step h _ _ => cases h
    | flip _ i => exact i.symm
    | chain _ _ i j => exact i.trans j
  · rintro rfl
    exact .same _

theorem existence {x : List A} (h : Seals r x) : ∃ w : List (Delta r), r ++ expand w = x := by
  obtain ⟨s,e⟩ := h.2.1
  obtain ⟨p,hp⟩ := expand_exists (r:=r) (t:=s) (by unfold Returns; rw [e]; exact h.2.2)
  exact ⟨p,by rw [hp,e]⟩

open scoped Classical in
def encode (x : List A) : List (Delta r) :=
  if h : Seals r x then (existence r h).choose else []

theorem recover {x : List A} (h : Seals r x) : r ++ expand (encode r x) = x := by
  rw [encode,dif_pos h]
  exact (existence r h).choose_spec
theorem unique {x : List A} (h : Seals r x) (t : List (Delta r)) (e : r ++ expand t = x) :
    t = encode r x := expand_injective t _ (List.append_cancel_left (e.trans (recover r h).symm))

def labels := (prune d).flatMap (fun z => encode r z.1 ++ encode r z.2)
abbrev Alphabet := {a // a ∈ labels d r}
theorem listed : Listed (Alphabet d r) := ⟨(labels d r).attach,List.mem_attach _⟩

def shrink (z : {z // z ∈ prune d}) : List (Alphabet d r) × List (Alphabet d r) :=
  ((encode r z.val.1).attachWith (fun a => a ∈ labels d r) (fun _ h =>
    List.mem_flatMap.mpr ⟨z.val,z.property,List.mem_append.mpr (.inl h)⟩),
   (encode r z.val.2).attachWith (fun a => a ∈ labels d r) (fun _ h =>
    List.mem_flatMap.mpr ⟨z.val,z.property,List.mem_append.mpr (.inr h)⟩))

def compressed : Rules (Alphabet d r) := (prune d).attach.map (shrink d r)
def liftWord (w : List (Alphabet d r)) := r ++ expand (w.map Subtype.val)

theorem exact_recovery (h : ∀ z ∈ prune d, Common r z.1 z.2) :
    (compressed d r).map (fun z => (liftWord d r z.1,liftWord d r z.2)) = prune d := by
  rw [compressed,List.map_map]
  have e : (fun z => (liftWord d r z.1,liftWord d r z.2)) ∘ (shrink d r) = Subtype.val := by
    funext z
    simp only [Function.comp_apply,liftWord,shrink,List.attachWith_map_subtype_val,
      recover r (h z.val z.property).1,recover r (h z.val z.property).2]
  rw [e,List.attach_map_subtype_val]

theorem compressed_distinct (h : ∀ z ∈ prune d, Common r z.1 z.2)
    (w : List (Alphabet d r) × List (Alphabet d r)) (hw : w ∈ compressed d r) :
    w.1 ≠ w.2 := by
  have H : (liftWord d r w.1,liftWord d r w.2) ∈ prune d := by
    have q : (liftWord d r w.1,liftWord d r w.2) ∈ (compressed d r).map
        (fun z => (liftWord d r z.1,liftWord d r z.2)) := List.mem_map.mpr ⟨w,hw,rfl⟩
    rwa [exact_recovery d r h] at q
  exact fun e => ((mem_prune d _).mp H).2 (congrArg (liftWord d r) e)

theorem used (a : Alphabet d r) : ∃ w ∈ compressed d r, a ∈ w.1 ++ w.2 := by
  obtain ⟨z,hz,g⟩ := List.mem_flatMap.mp a.property
  let i : {z // z ∈ prune d} := ⟨z,hz⟩
  refine ⟨shrink d r i,List.mem_map.mpr ⟨i,List.mem_attach _ _,rfl⟩,?_⟩
  have hv : a.val ∈ ((shrink d r i).1 ++ (shrink d r i).2).map Subtype.val := by
    simp only [shrink,i,List.map_append,List.attachWith_map_subtype_val]
    exact g
  obtain ⟨b,hb,h⟩ := List.mem_map.mp hv
  have e : b = a := Subtype.ext h
  exact e ▸ hb

namespace Overlap
abbrev a := false
abbrev b := true
abbrev aba := [a,b,a]
abbrev source := [a,b,a,b,a]

theorem atom : Atomic aba [b,a] := by
  refine ⟨by decide,⟨[a,b],rfl⟩,?_⟩
  rintro ( _ | ⟨i,u⟩ ) h hr ⟨t,ht⟩
  · contradiction
  obtain ⟨rfl,e⟩ := List.cons.inj ht
  cases u with
  | nil =>
    obtain ⟨l,hl⟩ := hr
    have H := congrArg List.reverse hl
    simp [aba,a,b] at H
  | cons j v =>
    obtain ⟨rfl,f⟩ := List.cons.inj e
    simp at f
    rw [f.1]

def letter : Delta aba := ⟨[b,a],atom⟩
theorem ababa : encode aba source = [letter] :=
  (unique aba ⟨by decide,⟨[b,a],rfl⟩,⟨[a,b],rfl⟩⟩ [letter] rfl).symm

end Overlap
end Integral.Family
