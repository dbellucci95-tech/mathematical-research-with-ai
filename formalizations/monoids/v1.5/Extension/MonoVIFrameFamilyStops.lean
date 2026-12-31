import MonoVIFrameFamilyCoords
import MonoidPaper.Alphabet

/-! Stopped tails for an arbitrary finite family of relations. -/
namespace Integral.Family
open Mono
universe u

variable {B D : Type u} {f : B → D} {a b : List B} {s t : List D} {d : Rules B}

theorem contextual (h : Steps d a b) (l q : List B) :
    Steps d (l ++ a ++ q) (l ++ b ++ q) := by
  induction h with
  | same => exact .same _
  | step hh x y =>
    simpa [List.append_assoc] using Steps.step hh (l++x) (y++q)
  | flip _ ih => exact .flip ih
  | chain _ _ ih ih' => exact .chain ih ih'

theorem product {u v : List B} (h : Steps d a b) (k : Steps d u v) :
    Steps d (a++u) (b++v) :=
  .chain (by simpa only [List.nil_append] using contextual h [] u)
    (by simpa only [List.append_nil] using contextual k b [])

theorem decompose (inj : OneToOne f) {u v : List D}
    (h : Steps (mapped f d) u v) :
    ∃ a b : List B, ∃ s t, Stop f s ∧ Stop f t ∧ u = a.map f ++ s ∧ v = b.map f ++ t ∧
      Steps d a b ∧ Steps (mapped f d) s t := by
  induction h with
  | same w =>
    obtain ⟨a,t,g,e⟩ := front_exists f w
    exact ⟨a,a,t,t,g,g,e,e,.same _,.same _⟩
  | step hp l q =>
    obtain ⟨⟨x,y⟩,hh,E⟩ := List.mem_map.mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj E
    obtain ⟨a,t,g,e⟩ := front_exists f l
    by_cases z : t = []
    · obtain ⟨b,s,k,m⟩ := front_exists f q
      refine ⟨a++x++b,a++y++b,s,s,k,k,?_,?_,.step hh _ _,.same _⟩ <;>
        simp [e,z,m,List.append_assoc]
    · refine ⟨a,a,t++x.map f++q,t++y.map f++q,?_,?_,?_,?_,.same _,.step hp _ _⟩
      · rw [List.append_assoc]; exact stop_extend g z _
      · rw [List.append_assoc]; exact stop_extend g z _
      · simp [e,List.append_assoc]
      · simp [e,List.append_assoc]
  | flip _ ih =>
    obtain ⟨a,b,s,t,g,k,e,m,h1,h2⟩ := ih
    exact ⟨b,a,t,s,k,g,m,e,.flip h1,.flip h2⟩
  | chain _ _ ih ih' =>
    obtain ⟨a,b,s,t,g,k,e,m,h1,h2⟩ := ih
    obtain ⟨c,j,u,v,w,l,q,n,h3,h4⟩ := ih'
    obtain ⟨rfl,rfl⟩ := front_unique inj k w (m.symm.trans q)
    exact ⟨a,j,s,v,g,l,e,n,.chain h1 h3,.chain h2 h4⟩

theorem front (inj : OneToOne f) (hs : Stop f s) (ht : Stop f t) :
    Steps (mapped f d) (a.map f ++ s) (b.map f ++ t) ↔
      Steps d a b ∧ Steps (mapped f d) s t := by
  constructor
  · intro h
    obtain ⟨c,j,u,v,g,k,e,m,h1,h2⟩ := decompose inj h
    obtain ⟨rfl,rfl⟩ := front_unique inj hs g e
    obtain ⟨rfl,rfl⟩ := front_unique inj ht k m
    exact ⟨h1,h2⟩
  · rintro ⟨h,k⟩
    exact product (image_steps f h) k

def rev (d : Rules B) := d.map (fun z => (z.1.reverse,z.2.reverse))
theorem reverse_steps (h : Steps d a b) :
    Steps (rev d) a.reverse b.reverse := by
  induction h with
  | same => exact .same _
  | @step p q hp l t =>
    have H : (p.reverse,q.reverse) ∈ rev d := List.mem_map.mpr ⟨(p,q),hp,rfl⟩
    simpa [List.append_assoc] using Steps.step H t.reverse l.reverse
  | flip _ ih => exact .flip ih
  | chain _ _ ih ih' => exact .chain ih ih'

theorem reverse_eq : rev (rev d) = d := by
  simp [rev,List.map_map,Function.comp_def]
theorem rev_map : rev (mapped f d) = mapped f (rev d) := by
  simp [rev,mapped,List.map_map,Function.comp_def]
theorem reverse_iff : Steps (rev d) a.reverse b.reverse ↔ Steps d a b :=
  ⟨fun h => by simpa only [reverse_eq,List.reverse_reverse] using reverse_steps h,reverse_steps⟩

theorem back (inj : OneToOne f) (hs : Stop f s.reverse) (ht : Stop f t.reverse) :
    Steps (mapped f d) (s ++ a.map f) (t ++ b.map f) ↔
      Steps (mapped f d) s t ∧ Steps d a b := by
  rw [← reverse_iff,List.reverse_append,List.reverse_append,← List.map_reverse,
    ← List.map_reverse,rev_map,front inj hs ht,reverse_iff,← rev_map,reverse_iff,and_comm]
end Integral.Family
