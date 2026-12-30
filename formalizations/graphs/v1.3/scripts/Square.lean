import GraphPaper
namespace SC.Width
variable {n x y u v : Nat}

/-- The alternative order in the text has one different intermediate partition. -/
def squarePart (x : Nat) :=
  if x = 1 then 0 else if x = 4 then 3 else if x = 5 then 2 else x

private theorem first (hn : 3 ≤ n) (hx : x ≤ 1) :
    (host n).E x y ↔ y = 2 ∨ y = 5 ∨ n+5 ≤ y := by
  simp only [host,edges]
  omega

private theorem leaves (hn : 3 ≤ n) (hx : 3 ≤ x ∧ x ≤ 4) :
    (host n).E x y ↔ y = n+4 := by
  simp only [host,edges]
  omega

private theorem opposite (hn : 3 ≤ n) (hx : x = 2 ∨ x = 5) (d : y ≠ 6) :
    (host n).E x y ↔ y ≤ 1 ∨ n+5 ≤ y := by
  rcases hx with rfl|rfl <;> simp [host,edges] <;> omega

private theorem variation (hn : 3 ≤ n) (eq : squarePart x = squarePart u)
    (e : (host n).E x y) (f : ¬ (host n).E u y) :
    squarePart x = 2 ∧ squarePart y = 6 := by
  have pair : x = u ∨ (x ≤ 1 ∧ u ≤ 1) ∨ (3 ≤ x ∧ x ≤ 4 ∧ 3 ≤ u ∧ u ≤ 4) ∨
      ((x = 2 ∨ x = 5) ∧ (u = 2 ∨ u = 5)) := by
    unfold squarePart at eq
    (repeat' split at eq) <;> omega
  rcases pair with rfl|a|a|a
  · exact False.elim (f e)
  · exact False.elim (f ((first hn a.2).mpr ((first hn a.1).mp e)))
  · exact False.elim (f ((leaves hn a.2.2).mpr ((leaves hn ⟨a.1,a.2.1⟩).mp e)))
  · have sy : y = 6 := Classical.byContradiction fun h =>
      f ((opposite hn a.2 h).mpr ((opposite hn a.1 h).mp e))
    rcases a.1 with rfl|rfl <;> simp [squarePart,sy]

theorem square_part_bound (hn : 3 ≤ n) : Good (host n) 1 squarePart := by
  intro a
  refine ⟨[if a = 2 then 6 else 2],by simp,?_⟩
  rintro b ⟨ne,x,y,u,v,hx,hy,hu,hv,px,py,pu,pv,m,d⟩
  by_cases e : (host n).E u y
  · have h := variation hn (py.trans pv.symm) ((host n).symm hu hy e)
      (fun r => d ((host n).symm hv hu r))
    rw [py] at h
    have nd : a ≠ 2 := fun s => ne (s.trans h.1.symm)
    simp [h.1,nd]
  have h := variation hn (px.trans pu.symm) m e
  rw [px,py] at h
  simp [h.1,h.2]

theorem square_part_mixed (hn : 3 ≤ n) : Mixed (host n) squarePart 2 6 := by
  refine ⟨by decide,5,6,2,6,?_⟩
  simp [host,edges,squarePart]
  omega

theorem square_transitions :
    (relab (relab (relab id 4 3) 1 0) 5 2 = squarePart) ∧
    (relab squarePart 2 0 = fun x => if x ≤ 2 ∨ x = 5 then 0 else if x = 4 then 3 else x) := by
  constructor <;> funext x <;> simp only [relab,id,squarePart] <;> (repeat' split) <;> omega

#print axioms SC.Width.square_part_bound
#print axioms SC.Width.square_part_mixed
#print axioms SC.Width.square_transitions
end SC.Width
