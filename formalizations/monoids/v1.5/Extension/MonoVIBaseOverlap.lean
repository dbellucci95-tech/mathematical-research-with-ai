import MonoVIBaseCyclic
import MonoUnbordered
/-!
The periodic tail also applies when the root is unbordered. Overlaps
of the full power are now possible, and their charges agree because
the norm is unchanged by sliding one root between the two contexts.
-/
namespace Mono.Power
set_option autoImplicit false
open NoOverlap
universe u
variable {A : Type u} {x y w l r s p : List A} {k : Nat}

theorem align (u : Unbordered w) (k n : Nat)
    (e : pw w n ++ r = p ++ (pw w (k+1) ++ s)) :
    (∃ t, p = pw w n ++ t ∧ r = t ++ (pw w (k+1) ++ s)) ∨ ∃ i, p = pw w i := by
  induction n generalizing p with
  | zero => exact .inl ⟨p,rfl,e⟩
  | succ n ih =>
    by_cases np : p = []
    · exact .inr ⟨0,np⟩
    rw [pw,pw,List.append_assoc,List.append_assoc w] at e
    obtain ⟨t,rfl,f⟩ := disjoint u e np
    rw [← List.append_assoc w (pw w k)] at f
    rcases ih f with ⟨z,rfl,h⟩|⟨i,rfl⟩
    · exact .inl ⟨z,by simp [pw],h⟩
    · exact .inr ⟨i+1,rfl⟩

def Slides (w : List A) (g : Vert A → Int) :=
  ∀ l t, g (l,PUnit.unit,w++t) = g (l++w,PUnit.unit,t)

theorem Slides.powers {g : Vert A → Int} (h : Slides w g) (i : Nat) (l t : List A) :
    g (l,PUnit.unit,pw w i++t) = g (l++pw w i,PUnit.unit,t) := by
  induction i generalizing l with
  | zero => simp [pw]
  | succ i ih => rw [pw,List.append_assoc,h,ih,List.append_assoc]

theorem slide_norm (h : Side w k x y) (nw : w ≠ [])
    {f : Vert A → Int} (hf : Respect (BasisRel x y) f) :
    Slides w (fun v => (Cycle.trail (rot w k) (k+1) v).eval f) := by
  intro l t
  have C := cycle h nw
  exact (Cycle.norm_rotate C hf (l,PUnit.unit,w++t)).symm.trans
    ((Cycle.trail_map C _).1 (rot w k (l,PUnit.unit,w++t)) (l++w,PUnit.unit,t) ⟨.same _,rfl,inv_right h t⟩ f hf)

variable {μ : List A → Nat} (d : Decreases (pw w (k+1)) [] μ) (g : Vert A → Int)

include d in
theorem overlap_diamond (u : Unbordered w) (sl : Slides w g)
    (hg : Respect (BasisRel (pw w (k+1)) []) g)
    (z : List A) (ih : ∀ l r, μ (l ++ pw w (k+1) ++ r) < μ z →
       charge d g (l ++ pw w (k+1) ++ r) = charge d g (l ++ [] ++ r) + g (l,PUnit.unit,r))
    (l r p s : List A) (e : z = l ++ pw w (k+1) ++ r)
    (f : z = (l ++ p) ++ pw w (k+1) ++ s) :
    charge d g (l ++ [] ++ r) + g (l,PUnit.unit,r) =
    charge d g (l ++ p ++ [] ++ s) + g (l ++ p,PUnit.unit,s) := by
  have t := e.symm.trans f
  simp only [List.append_assoc] at t
  have q := List.append_cancel_left t
  rcases align u k (k+1) q with ⟨m,rfl,rfl⟩|⟨i,rfl⟩
  · have a := ih (l ++ [] ++ m) s (by
      rw [e]
      simpa only [List.append_assoc] using d l (m ++ (pw w (k+1) ++ s)))
    have b := ih l (m ++ ([] ++ s)) (by
      rw [f]
      simpa only [List.append_assoc] using d (l ++ (pw w (k+1) ++ m)) s)
    have c := hg (l ++ pw w (k+1) ++ m,PUnit.unit,s) (l ++ [] ++ m,PUnit.unit,s)
      ⟨.step _ _,rfl,.same _⟩
    have j := hg (l,PUnit.unit,m ++ (pw w (k+1) ++ s)) (l,PUnit.unit,m ++ ([] ++ s))
      ⟨.same _,rfl,by simpa only [List.append_assoc] using Rel.step (x:=pw w (k+1)) (y:=[]) m s⟩
    simp only [List.append_assoc] at a b c ⊢
    omega
  · rw [← List.append_assoc,← pw_add,Nat.add_comm i (k+1),pw_add w (k+1) i,List.append_assoc] at q
    have j := List.append_cancel_left q
    rw [j,sl.powers]
    simp

include d in
theorem overlap_step (h : Unbordered w) (sl : Slides w g) (hg : Respect (BasisRel (pw w (k+1)) []) g) (l r : List A) :
    charge d g (l ++ (pw w (k+1)) ++ r) = charge d g (l ++ [] ++ r) + g (l,PUnit.unit,r) := by
  suffices ∀ n : Nat, ∀ l r, μ (l ++ (pw w (k+1)) ++ r) = n →
      charge d g (l ++ (pw w (k+1)) ++ r) = charge d g (l ++ [] ++ r) + g (l,PUnit.unit,r) from
    this _ _ _ rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l r e
    let W := l ++ (pw w (k+1)) ++ r
    have K : ∃ q : List A × List A, W = q.1 ++ (pw w (k+1)) ++ q.2 := ⟨(l,r),rfl⟩
    have recu := fun l' r' (z : μ (l' ++ (pw w (k+1)) ++ r') < μ W) =>
      ih _ (lt_of_lt_of_eq z e) l' r' rfl
    change charge d g W = _
    rw [charge, dif_pos K]
    have z := K.choose_spec
    generalize K.choose = q at z ⊢
    obtain ⟨p,s⟩ := q
    change W = p ++ (pw w (k+1)) ++ s at z
    have u : l <+: W := ⟨(pw w (k+1)) ++ r, (List.append_assoc _ _ _).symm⟩
    have v : p <+: W := ⟨(pw w (k+1)) ++ s, by rw [z,List.append_assoc]⟩
    rcases List.prefix_or_prefix_of_prefix u v with ⟨a,rfl⟩|⟨a,b⟩
    · exact (overlap_diamond d g h sl hg W recu l r a s rfl z).symm
    · have f := overlap_diamond d g h sl hg W recu p s a r z (by rw [b])
      rw [b] at f
      exact f

theorem overlap_potential (u : Unbordered w) (nw : w ≠ []) (sl : Slides w g)
    (hg : Respect (BasisRel (pw w (k+1)) []) g) :
    ∃ f : List A → Int, ∀ l r,
      f (l ++ pw w (k+1) ++ r) - f (l ++ [] ++ r) = g (l,PUnit.unit,r) := by
  have d : Decreases (pw w (k+1)) [] List.length := by
    intro l r
    have j := List.length_pos_iff.mpr nw
    simp only [pw,List.length_append,List.length_nil]
    omega
  exact ⟨charge d g,fun l r => by rw [overlap_step d g u sl hg]; omega⟩

theorem unbordered_kernel (h : Side w k x y) (nw : w ≠ []) (u : Unbordered w) :
    Kernel w k x y := by
  intro z hz f hf
  let G (v : Vert A) := (Cycle.trail (rot w k) (k+1) v).eval f
  have H : Respect (BasisRel x y) G :=
    fun i j e => (Cycle.trail_map (cycle h nw) _).1 i j e f hf
  have sl := slide_norm h nw hf
  have pot : ∃ q : List A → Int, ∀ l r,
      q (l ++ x ++ r) - q (l ++ y ++ r) = G (l,PUnit.unit,r) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact overlap_potential G u nw sl H
    · obtain ⟨q,e⟩ := overlap_potential (k:=k) G u nw sl
        (fun i j r => H i j ⟨swapped r.1,r.2.1,swapped r.2.2⟩)
      exact ⟨fun w => -q w,by intro l r; dsimp only; have := e l r; omega⟩
  obtain ⟨q,e⟩ := pot
  have m := kills G H e ((face_kernel x y z).mp hz)
  have E : (fun v => (generator x y v).eval q) = G := by
    funext v
    rcases v with ⟨l,⟨⟩,r⟩
    exact e l r
  rw [eval_bind,E] at m
  rw [eval_bind,Lin.eval]
  exact m

theorem unbordered_power (ha : Listed A) (h : Side w k x y)
    (nw : w ≠ []) (u : Unbordered w) : FreeInfinity x y :=
  kernel_resolution ha h nw (unbordered_kernel h nw u)
end Mono.Power
