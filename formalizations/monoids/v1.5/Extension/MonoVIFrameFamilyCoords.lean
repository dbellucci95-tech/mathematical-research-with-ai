import MonoVIFrameFamily
import MonoidPaper.Coordinates

/-! Equality in the ambient monoid and in the finite compression for a whole list of rules. -/
namespace Integral.Family
open Mono
universe u

variable {A B : Type u} {r : List A} {d : Rules (Delta r)}
   {x y l a q b : List A} {u w : List (Delta r)}

def expanded (d : Rules (Delta r)) : Rules A :=
  d.map (fun z => (r ++ expand z.1,r ++ expand z.2))

theorem lift_steps (h : Steps d u w) (l q : List A) :
    Steps (expanded d) (inContext l r q u) (inContext l r q w) := by
  induction h with
  | same => exact .same _
  | @step p v hp t s =>
    obtain ⟨a,ha⟩ := expanded_returns t
    have H : (r ++ expand p,r ++ expand v) ∈ expanded d := List.mem_map.mpr ⟨(p,v),hp,rfl⟩
    have z := Steps.step H (l++a) (expand s ++ q)
    simp only [inContext,expand_append,List.append_assoc]
    simp only [List.append_assoc] at z
    rw [← List.append_assoc a r,← List.append_assoc a r,ha] at z
    simpa [List.append_assoc] using z
  | flip _ ih => exact .flip ih
  | chain _ _ ih ih' => exact .chain ih ih'

def Match (d : Rules (Delta r)) (x y : List A) :=
  x = y ∨ ∃ l q, Initial r l ∧ Terminal r q ∧ ∃ u w,
    x = inContext l r q u ∧ y = inContext l r q w ∧ Steps d u w

theorem descend (h : Steps (expanded d) x y) : Match d x y := by
  induction h with
  | same => exact .inl rfl
  | step hp t s =>
    obtain ⟨⟨p,v⟩,hh,e⟩ := List.mem_map.mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨l,hl,u,hu⟩ := initial_split r t
    obtain ⟨q,hq,w,hw⟩ := terminal_split r s
    right
    refine ⟨l,q,hl,hq,u++p++w,u++v++w,?_,?_,.step hh _ _⟩ <;>
      rw [← List.append_assoc t r,hu,hw] <;> simp [inContext,expand_append,List.append_assoc]
  | flip _ ih =>
    rcases ih with eq | ⟨l,q,i,k,u,w,h,g,d'⟩
    · exact .inl eq.symm
    · exact .inr ⟨l,q,i,k,w,u,g,h,.flip d'⟩
  | chain _ _ ih ih' =>
    rcases ih with rfl | ⟨l,q,i,k,u,w,h,g,d'⟩
    · exact ih'
    rcases ih' with rfl | ⟨a,b,j,m,t,s,f,o,c⟩
    · exact .inr ⟨l,q,i,k,u,w,h,g,d'⟩
    obtain ⟨rfl,rfl,rfl⟩ := coordinates_unique i j k m (g.symm.trans f)
    exact .inr ⟨l,q,i,k,u,s,h,o,.chain d' c⟩

theorem coordinates (i : Initial r l) (j : Initial r a) (k : Terminal r q) (m : Terminal r b) :
    Steps (expanded d) (inContext l r q u) (inContext a r b w) ↔
    l = a ∧ q = b ∧ Steps d u w := by
  constructor
  · intro h
    rcases descend h with e|⟨l',q',i',k',z,t,f,g,c⟩
    · obtain ⟨rfl,rfl,rfl⟩ := coordinates_unique i j k m e
      exact ⟨rfl,rfl,.same _⟩
    obtain ⟨rfl,rfl,rfl⟩ := coordinates_unique i i' k k' f
    obtain ⟨rfl,rfl,rfl⟩ := coordinates_unique j i m k g
    exact ⟨rfl,rfl,c⟩
  · rintro ⟨rfl,rfl,h⟩
    exact lift_steps h l q

def mapped (f : A → B) (s : Rules A) : Rules B :=
  s.map (fun z => (z.1.map f,z.2.map f))

theorem image_steps {s : Rules A} (f : A → B) (h : Steps s x y) :
    Steps (mapped f s) (x.map f) (y.map f) := by
  induction h with
  | same => exact .same _
  | @step p v hp t z =>
    simp only [List.map_append]
    exact .step (List.mem_map.mpr ⟨(p,v),hp,rfl⟩) _ _
  | flip _ ih => exact .flip ih
  | chain _ _ ih ih' => exact .chain ih ih'

theorem retract_steps {s : Rules A} {j k : List B} (f : A → B) (g : B → List A)
    (hg : ∀ a, g (f a) = [a]) (h : Steps (mapped f s) j k) :
    Steps s (j.flatMap g) (k.flatMap g) := by
  have E (w : List A) : (w.map f).flatMap g = w := by
    induction w with
    | nil => rfl
    | cons a t i => simp only [List.map_cons,List.flatMap_cons,hg,i,List.singleton_append]
  induction h with
  | same => exact .same _
  | step hp t z =>
    obtain ⟨⟨p,v⟩,hh,e⟩ := List.mem_map.mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp only [List.flatMap_append,E]
    exact .step hh _ _
  | flip _ ih => exact .flip ih
  | chain _ _ ih ih' => exact .chain ih ih'

theorem faithful (s : Rules A) (f : A → B) (g : B → List A)
    (hg : ∀ a, g (f a) = [a]) :
    Steps (mapped f s) (x.map f) (y.map f) ↔ Steps s x y := by
  have E (w : List A) : (w.map f).flatMap g = w := by
    induction w with
    | nil => rfl
    | cons a t i => simp only [List.map_cons,List.flatMap_cons,hg,i,List.singleton_append]
  refine ⟨fun h => ?_,image_steps f⟩
  simpa only [E] using retract_steps f g hg h

theorem finite_coordinates (s : Rules A) (h : ∀ z ∈ prune s, Common r z.1 z.2)
    (i : Initial r l) (j : Initial r a) (k : Terminal r q) (m : Terminal r b)
    (t v : List (Alphabet s r)) :
    Steps s (inContext l r q (t.map Subtype.val)) (inContext a r b (v.map Subtype.val)) ↔
    l = a ∧ q = b ∧ Steps (compressed s r) t v := by
  classical
  let g (c : Delta r) : List (Alphabet s r) := if h : c ∈ labels s r then [⟨c,h⟩] else []
  have hg (c : Alphabet s r) : g c.val = [c] := by
    simp only [g,dif_pos c.property]
  have e : expanded (mapped Subtype.val (compressed s r)) = prune s := by
    rw [expanded,mapped,List.map_map]
    exact exact_recovery s r h
  rw [prune_iff,← e,coordinates i j k m,faithful _ _ g hg]
end Integral.Family
