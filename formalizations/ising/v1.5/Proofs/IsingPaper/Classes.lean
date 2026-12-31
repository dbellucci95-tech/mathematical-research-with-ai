import IsingPaper.Local
import IsingPaper.Pulse
/-! Class indicators for the relation defined by all available diagonal tests. -/
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K} {A : Mat n K → Prop}
    {M T U Q : Mat n K} {obs : X n → Int} {t : Laws s} {x y : X n}

def Agree (s : Scalars K) (A : Mat n K → Prop) (x y : X n) :=
  ∀ f, A (diagonal s f) → f x = f y
def mask (s : Scalars K) (A : Mat n K → Prop) (x : X n) : Mat n K :=
  diagonal s (fun i => if Agree s A x i then s.u else s.z)

theorem agreeRefl (s : Scalars K) (A : Mat n K → Prop) (x : X n) : Agree s A x x := fun _ _ => rfl
theorem Agree.symm (e : Agree s A x y) : Agree s A y x := fun _ h => (e _ h).symm
theorem Agree.trans {z : X n} (e : Agree s A x y) (d : Agree s A y z) :
    Agree s A x z := fun _ h => (e _ h).trans (d _ h)

theorem classMask (t : Coordinates s) (l : StateList L) (c : Closed s L A)
    (one : A (diagonal s (fun _ => s.u))) (x : X n) : A (mask s A x) := by
  have aux (r : List (X n)) : ∃ f : X n → K, A (diagonal s f) ∧ f x = s.u ∧
      (∀ i, i ∈ r → ¬ Agree s A x i → f i = s.z) := by
    induction r with
    | nil => exact ⟨_,one,rfl,fun _ h => by contradiction⟩
    | cons y r ih =>
      obtain ⟨f,a,b,d⟩ := ih
      by_cases e : Agree s A x y
      · refine ⟨f,a,b,?_⟩
        intro i hi ne
        exact d i ((List.mem_cons.mp hi).resolve_left (fun eq => ne (eq.symm ▸ e))) ne
      have ex : ∃ g, A (diagonal s g) ∧ g x ≠ g y :=
        Classical.byContradiction fun no => e
          (fun g ag => Classical.byContradiction fun eq => no ⟨g,ag,eq⟩)
      obtain ⟨g,ag,ne⟩ := ex
      obtain ⟨d',hd⟩ := t.shift (g y)
      obtain ⟨u,eu⟩ := s.inv _ (fun h => ne ((hd (g x)).mp h))
      let p := fun i => s.mul u (s.add (g i) d')
      have ap : A (diagonal s p) := by
        refine Eq.mpr (congrArg A ?_) (c.2.2.1 u _ (c.2.1 _ _ ag (c.2.2.1 d' _ one)))
        funext i j
        by_cases ij : i=j <;> simp [p,diagonal,ij,s.mu,s.mz,s.az]
      refine ⟨_,diagMul l c a ap,by simp [b,p,eu,s.um],?_⟩
      intro i hi no
      rcases List.mem_cons.mp hi with eq|u
      · simp [eq,p,(hd _).mpr rfl,s.mz]
      rw [d _ u no,s.zm]
  obtain ⟨f,af,a,b⟩ := aux L
  refine Eq.mpr (congrArg A ?_) af
  unfold mask
  apply congrArg (diagonal s)
  funext i
  by_cases e : Agree s A x i
  · rw [if_pos e,← e f af,a]
  rw [if_neg e,b i (l.2 _) e]

theorem cutClasses (s : Scalars K) (l : StateList L) (c : Closed s L A)
    (q : A Q) (mx : A (mask s A x)) (my : A (mask s A y)) :
    A (fun i j => if Agree s A x i ∧ Agree s A y j then Q i j else s.z) := by
  refine Eq.mpr (congrArg A ?_) (c.2.2.2 _ _ mx (c.2.2.2 _ _ q my))
  funext i j
  unfold product
  rw [sum_one _ l.1 (l.2 i) (fun k _ ne => by simp [mask,diagonal,Ne.symm ne,s.zm])]
  rw [sum_one _ l.1 (l.2 j) (fun k _ ne => by simp [mask,diagonal,ne,s.mz])]
  by_cases a : Agree s A x i <;> by_cases b : Agree s A y j <;>
    simp [mask,diagonal,a,b,s.mu,s.um,s.zm,s.mz]

theorem productNe (t : Laws s) {a b : K} (ha : a ≠ s.z) (hb : b ≠ s.z) :
    s.mul a b ≠ s.z := by
  obtain ⟨d,h⟩ := s.inv _ ha
  intro e
  apply hb
  calc b = s.mul s.u b := (s.um _).symm
       _ = s.mul d (s.mul a b) := by rw [t.mAssoc,h]
       _ = s.z := by rw [e,s.mz]

end
end Ising
