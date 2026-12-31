import IsingPaper.QuotientSpec
import IsingPaper.Second
import IsingPaper.Pieces
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K}
    {M Q T U P : Mat n K} {obs : X n → Int} {t : Laws s} {E : X n → X n → Prop}

theorem orbitEquivalence (n : Nat) : Equivalence (@orbit n) := by
  refine ⟨fun _ => .inl rfl,?_,?_⟩
  · intro x y h
    rcases h with rfl|rfl
    · exact .inl rfl
    exact .inr (refl_refl _).symm
  intro x y z e g
  rcases g with rfl|rfl
  · exact e
  rcases e with rfl|rfl
  · exact .inr rfl
  exact .inl (refl_refl _)

theorem constOrbit : (@ConstOn n K orbit) = Symmetric := by
  funext f
  apply propext
  constructor
  · exact fun h x => (h x _ (.inr rfl)).symm
  rintro h i j (rfl|rfl)
  · rfl
  exact (h i).symm

theorem constSpace (s : Scalars K) (E : X n → X n → Prop) :
    linearSpace s (ConstOn E) :=
  ⟨fun _ _ _ => rfl,fun _ _ h g i j b => by simp [h i j b,g i j b],
    fun _ _ h i j b => by simp [h i j b]⟩

theorem strongStable (t : Laws s) (l : StateList L)
    (h : Strong s L obs T U E) (g : Generated s L obs T U M) :
    Preserves s L M (ConstOn E) := by
  apply g _ (presClosed t _ (constSpace s E)) _ h.2.2.1 h.2.2.2
  · intro a f p
    change ConstOn E (act s L (level s obs a) f)
    unfold level
    rw [actDiag s l]
    intro i j e
    simp [p i j e,h.2.1 i j e]
  intro f p
  change ConstOn E (act s L (diagonal s (fun _ => s.u)) f)
  simpa only [actDiag s l,s.um] using p

theorem strongRefines (hn : 6 ≤ n) (l : StateList L)
    (r : LocalInputs s t.toCoordinates L obs T U Q) (h : Strong s L obs T U E)
    {x y : X n} (e : E x y) : orbit x y := by
  apply sameReadout.mp
  intro a
  let f := fun (x : X n) => t.value (readout a x)
  have g : Generated s L obs T U (diagonal s f) :=
    (nearestGoal n hn K s t L l obs T U Q r).layers a
  have v : ConstOn E (act s L (diagonal s f) (fun _ => s.u)) :=
    strongStable t l h g _ (fun _ _ _ => rfl)
  simp only [actDiag s l,s.mu] at v
  exact t.inject _ _ (v _ _ e)

theorem matchAt (s : Scalars K) (l : StateList L) {x : X n} (ne : x ≠ reflect x)
    (z : X n) (f : Vec n K) :
    act s L (matchMat s x z) f x = f z ∧
    act s L (matchMat s x z) f (reflect x) = f (reflect z) := by
  constructor
  · unfold act
    rw [sum_one _ l.1 (l.2 z) (fun k _ kz => by simp [matchMat,kz,ne,s.zm])]
    simp [matchMat,s.um]
  unfold act
  rw [sum_one _ l.1 (l.2 (reflect z)) (fun k _ kz => by simp [matchMat,kz,Ne.symm ne,s.zm])]
  simp [matchMat,s.um]

theorem strongClassification (hn : 6 ≤ n) (l : StateList L)
    (r : LocalInputs s t.toCoordinates L obs T U Q) :
    Strong s L obs T U E ↔ E = Eq ∨ E = orbit := by
  constructor
  · intro h
    by_cases nontrivial : ∃ x y, E x y ∧ x ≠ y
    · obtain ⟨x,y,e,ne⟩ := nontrivial
      have hy := (strongRefines hn l r h e).resolve_left (Ne.symm ne)
      subst y
      right
      funext i j
      apply propext
      refine ⟨strongRefines hn l r h,?_⟩
      rintro (rfl|rfl)
      · exact h.1.refl _
      let f := fun k => if E i k then s.u else s.z
      have p : ConstOn E f := by
        intro u v uv
        have d : E i u ↔ E i v :=
          ⟨fun a => h.1.trans a uv, fun a => h.1.trans a (h.1.symm uv)⟩
        simp only [f,d]
      have g := localCommutant hn l r _ (matchEquivariant s x i)
      have v : ConstOn E (act s L (matchMat s x i) f) := strongStable t l h g f p
      have eq := v _ _ e
      obtain ⟨a,b⟩ := matchAt s l ne i f
      rw [a,b] at eq
      apply Classical.byContradiction
      intro no
      simp [f,h.1.refl,no,distinctScalars t] at eq
    left; funext i j; apply propext
    exact ⟨fun e => Classical.byContradiction fun ne => nontrivial ⟨i,j,e,ne⟩,
      by rintro rfl; exact h.1.refl _⟩
  rintro (rfl|rfl)
  · exact ⟨⟨fun _ => rfl,Eq.symm,Eq.trans⟩,fun _ _ e => congrArg _ e,
      fun _ _ _ _ e => by cases e; rfl,fun _ _ _ _ e => by cases e; rfl⟩
  unfold Strong
  rw [constOrbit,constOrbit]
  exact ⟨orbitEquivalence n,r.sensor,actSymmetric t.toCoordinates l r.baseline,
    actSymmetric t.toCoordinates l r.tagged⟩

theorem quotientGoal : QuotientGoal := by
  intro n hn K s t L l obs T U Q P r E
  refine ⟨strongClassification hn l r,?_⟩
  rw [strongClassification hn l r,descentGoal n K s t L l P]
  constructor
  · rintro ⟨(e|e),p⟩
    · exact .inl e
    rw [e,constOrbit] at p
    exact .inr ⟨e,p⟩
  rintro (rfl|⟨rfl,p⟩)
  · exact ⟨.inl rfl,fun _ _ _ _ e => by cases e; rfl⟩
  exact ⟨.inr rfl,by rw [constOrbit]; exact p⟩

end
end Ising
