import IsingPaper.Spectra
import IsingPaper.Commutant
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {A : Mat n K → Prop}
    {s : Scalars K} {x y z : X n} {M Q : Mat n K}

theorem sameReadout : (∀ a : Datum n, readout a x = readout a y) ↔ orbit x y := by
  rw [← separation]
  constructor
  · intro h
    refine ⟨?_,fun i hi => h (.pair i hi),fun i j hi hj lt => h (.cross i j hi hj lt)⟩
    intro i hi
    have e : sign (x i) = sign (y i) := h (.single i hi)
    cases u : x i <;> cases v : y i <;> simp [u,v,sign] at e ⊢
  rintro ⟨f,g,h⟩ a
  cases a with
  | single i hi => simp [readout,f i hi]
  | pair i hi => exact g i hi
  | cross i j hi hj lt => exact h i j hi hj lt

theorem diagMul (l : StateList L) (c : Closed s L A) {f g : X n → K}
    (a : A (diagonal s f)) (b : A (diagonal s g)) :
    A (diagonal s (fun i => s.mul (f i) (g i))) := by
  refine Eq.mpr (congrArg A ?_) (c.2.2.2 _ _ a b)
  funext i j
  unfold product
  rw [sum_one _ l.1 (l.2 i) (fun k _ ne => by simp [diagonal,Ne.symm ne,s.zm])]
  by_cases ij : i = j <;> simp [diagonal,ij,s.mz]

private theorem bump (t : Coordinates s) (c : Closed s L A)
    (one : A (diagonal s (fun _ => s.u)))
    (data : ∀ a : Datum n, A (diagonal s fun x => t.value (readout a x)))
    (ne : ¬ orbit x y) :
    ∃ f : X n → K, A (diagonal s f) ∧ (∀ i, orbit x i → f i = s.u) ∧ f y = s.z := by
  have ex : ∃ a : Datum n, readout a x ≠ readout a y := by
    exact Classical.byContradiction fun h => ne (sameReadout.mp
      (fun a => Classical.byContradiction fun d => h ⟨a,d⟩))
  obtain ⟨a,d⟩ := ex
  obtain ⟨b,h⟩ := t.shift (t.value (readout a y))
  have p := s.inv _ (fun e => d (t.inject _ _ ((h (t.value (readout a x))).mp e)))
  obtain ⟨u,eu⟩ := p
  refine ⟨fun i => s.mul u (s.add (t.value (readout a i)) b),?_,?_,?_⟩
  · refine Eq.mpr (congrArg A ?_) (c.2.2.1 u _ (c.2.1 _ _ (data a) (c.2.2.1 b _ one)))
    funext i j
    by_cases ij : i=j <;> simp [diagonal,ij,s.mu,s.mz,s.az]
  · intro i e; dsimp only; rw [←sameReadout.mpr e a, eu]
  dsimp only; rw [(h _).mpr rfl,s.mz]

theorem interpolate (t : Coordinates s) (l : StateList L) (c : Closed s L A)
    (one : A (diagonal s (fun _ => s.u)))
    (data : ∀ a : Datum n, A (diagonal s fun x => t.value (readout a x))) (x : X n) :
    A (project s x) := by
  have aux (r : List (X n)) : ∃ f : X n → K, A (diagonal s f) ∧
      (∀ i, orbit x i → f i = s.u) ∧ (∀ i, i ∈ r → ¬ orbit x i → f i = s.z) := by
    induction r with
    | nil => exact ⟨_,one,fun _ _ => rfl,fun _ h => by contradiction⟩
    | cons y r ih =>
      obtain ⟨f,a,b,d⟩ := ih
      by_cases e : orbit x y
      · refine ⟨f,a,b,?_⟩
        intro i hi ne
        exact d i ((List.mem_cons.mp hi).resolve_left (fun eq => ne (eq.symm ▸ e))) ne
      obtain ⟨g,ag,bg,dg⟩ := bump t c one data e
      refine ⟨_,diagMul l c a ag,fun i h => by rw [bg i h,s.mu,b i h],?_⟩
      intro i hi ne
      rcases List.mem_cons.mp hi with eq|u
      · rw [eq,dg,s.mz]
      rw [d _ u ne,s.zm]
  obtain ⟨f,af,a,b⟩ := aux L
  refine Eq.mpr (congrArg A ?_) af
  funext i j
  by_cases ij : i=j
  · by_cases e : orbit x i
    · simp [project,diagonal,←ij,e,a i e]
    simp [project,diagonal,←ij,e,b i (l.2 _) e]
  simp [project,diagonal,ij]
end
end Ising
