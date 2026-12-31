import IsingPaper.Orbit
namespace Ising
set_option autoImplicit false
variable {n : Nat} {x y z : X n} {i j : Fin n}

theorem Adj.symm (e : Adj x y) : Adj y x := by
  obtain ⟨i,h,p⟩ := e
  exact ⟨i,Ne.symm h,fun a b => (p a b).symm⟩

theorem Adj.ne (e : Adj x y) : x ≠ y := by
  rintro rfl; obtain ⟨i,h,_⟩ := e; exact h rfl

theorem Adj.reflects (e : Adj x y) : Adj (reflect x) (reflect y) := by
  obtain ⟨i,h,p⟩ := e
  exact ⟨rev i,by simpa [reflect] using h,fun j hj => p _ (fun t => hj (by rw [← t,rev_rev]))⟩

theorem Asym.ne (h : Asym x) : x ≠ reflect x := by
  intro e; obtain ⟨i,m⟩ := h; exact m (congrFun e i)
theorem fixed (h : ¬Asym x) : reflect x = x := by
  funext i; exact Classical.byContradiction fun m => h ⟨i,Ne.symm m⟩
theorem Asym.reflects (h : Asym x) : Asym (reflect x) := by
  obtain ⟨i,m⟩ := h; exact ⟨i,by simpa [reflect] using Ne.symm m⟩

theorem Walk.source (w : Walk x y) : Asym x := by cases w <;> assumption
theorem Walk.trans (p : Walk x y) (q : Walk y z) : Walk x z := by
  induction p with
  | stay => exact q
  | step h e _ ih => exact .step h e (ih q)
theorem Walk.symm (p : Walk x y) : Walk y x := by
  induction p with
  | stay h => exact .stay h
  | step h e r ih => exact ih.trans (.step r.source e.symm (.stay h))

private theorem change (m : x i ≠ x (rev i)) (y : X n) (a : x i = y i)
    (b : x (rev i) = y (rev i)) (l : List (Fin n)) (c : ∀ j, j ∉ l → x j = y j) :
    Walk x y := by
  induction l generalizing x with
  | nil => have : x = y := funext fun j => c j (by simp)
           exact this ▸ (Walk.stay (x:=x) ⟨i,m⟩) -- transport only endpoint
  | cons k l ih =>
    by_cases e : x k = y k
    · refine ih m a b ?_
      intro j hj
      by_cases t : j = k
      · exact t.symm ▸ e
      exact c j (by simp [t,hj])
    let z := fun j => if j = k then y k else x j
    have d : i ≠ k := fun t => e (t ▸ a)
    have f : rev i ≠ k := fun t => e (t ▸ b)
    have A : z i = x i := if_neg d
    have B : z (rev i) = x (rev i) := if_neg f
    have edge : Adj x z := ⟨k,by simpa [z] using e,fun j h => by simp [z,h]⟩
    refine .step ⟨i,m⟩ edge (ih (by rwa [A,B]) (A.trans a) (B.trans b) ?_)
    intro j hj
    by_cases t : j = k
    · simp [t,z]
    rw [show z j = x j from if_neg t]
    exact c j (by simp [t,hj])

private theorem guarded (m : x i ≠ x (rev i)) (a : x i = y i) (b : x (rev i) = y (rev i)) :
    Walk x y := by
  apply change m y a b (List.ofFn id)
  intro j hj; exact (hj (List.mem_ofFn.mpr ⟨j,rfl⟩)).elim

private theorem joinGuards (m : x i ≠ x (rev i)) (h : y j ≠ y (rev j))
    (d : j ≠ i) (f : j ≠ rev i) : Walk x y := by
  let z : X n := fun k => if k=i ∨ k=rev i then x k else y k
  have t : rev j ≠ i := fun e => f (by rw [←e,rev_rev])
  have u : rev j ≠ rev i := fun e => d (rev_inj e)
  have p : Walk x z := guarded m (by simp [z]) (by simp [z])
  have q : Walk y z := guarded h (by simp [z,d,f]) (by simp [z,t,u])
  exact p.trans q.symm

private theorem other (hn : 6 ≤ n) (i : Fin n) : ∃ k : Fin n, k ≠ rev k ∧ k ≠ i ∧ k ≠ rev i := by
  let a : Fin n := ⟨1,by omega⟩
  let b : Fin n := ⟨2,by omega⟩
  by_cases z : i = a ∨ i = rev a
  · refine ⟨b,?_⟩
    rcases z with rfl|rfl <;> (try simp only [rev_rev]) <;> simp [a,b,rev] <;> omega
  refine ⟨a,?_,fun h => z (.inl h.symm),fun h => z (.inr (by rw [h,rev_rev]))⟩
  intro h; have p := congrArg Fin.val h; simp [a,rev] at p; omega

theorem connected : Connected := by
  rintro n hn x y ⟨i,m⟩ ⟨j,h⟩
  by_cases z : j = i ∨ j = rev i
  · obtain ⟨k,ne,d,f⟩ := other hn i
    let u : X n := fun t => decide (t = k)
    have mix : u k ≠ u (rev k) := by simp [u,Ne.symm ne]
    have a := joinGuards m mix d f
    have b : Walk y u := by
      rcases z with rfl|rfl
      · exact joinGuards h mix d f
      · exact joinGuards h mix f (by rwa [rev_rev])
    exact a.trans b.symm
  exact joinGuards m h (fun p => z (.inl p)) (fun p => z (.inr p))

theorem fixedNeighbor : FixedNeighbor := by
  intro n hn x h
  obtain ⟨k,ne,_⟩ := other hn ⟨0,by omega⟩
  let y : X n := fun j => if j = k then !(x k) else x j
  have e : x (rev k) = x k := congrFun (fixed h) k
  refine ⟨y,⟨k,?_⟩, k,?_,fun j d => by simp [y,d]⟩
  · simp [y,Ne.symm ne,e]
  · simp [y]

theorem uniqueMatching : UniqueMatching := by
  rintro n x y hx ⟨k,m⟩ ⟨i,hi,pi⟩ ⟨j,hj,pj⟩
  have diff (a : Fin n) (d : y a ≠ y (rev a)) : a = i ∨ a = j := by
    by_cases e : a = i
    · exact .inl e
    right; exact Classical.byContradiction fun z => d ((pi a e).symm.trans (pj a z))
  have ne : k ≠ rev k := fun z => m (congrArg y z)
  have t := diff k m
  have f := diff (rev k) (by rwa [rev_rev,ne_eq,eq_comm])
  have h : rev i = j ∧ i ≠ j := by
    rcases t with rfl|rfl <;> rcases f with p|p
    · exact (ne p.symm).elim
    · exact ⟨p,by rwa [← p]⟩
    · exact ⟨by rw [← p,rev_rev],by rw [← p]; exact Ne.symm ne⟩
    · exact (ne p.symm).elim
  obtain ⟨a,ha⟩ := hx
  have eq : x i = x (rev i) := (pj i h.2).trans (pi (rev i) (h.1.symm ▸ Ne.symm h.2)).symm
  by_cases ai : a = i
  · exact ha (ai.symm ▸ eq)
  by_cases aj : a = j
  · rw [aj,← h.1,rev_rev] at ha; exact ha eq.symm
  have ri : rev a ≠ i := fun z => aj (by rw [← h.1,← z,rev_rev])
  exact ha ((pj a aj).trans (pi (rev a) ri).symm)
end Ising
