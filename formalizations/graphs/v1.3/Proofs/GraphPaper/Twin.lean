import GraphPaper.Widths

namespace SC.Width
variable {G H : Graph} {n i k x y u v z : Nat} {p : Lab}
theorem pull_tw (e : Emb G H) (h : Merges H k p) : Merges G k (fun i => p (e.f i)) := by
  induction h with
  | done b => exact .done (fun _ _ i j => b _ _ (e.mem i) (e.mem j))
  | @step p a b g _ ih =>
    refine .step (a:=a) (b:=b) ?_ ih
    intro c
    obtain ⟨l,m,t⟩ := g c
    refine ⟨l,m,?_⟩
    rintro d ⟨ne,x,y,u,v,hx,hy,hu,hv,px,py,pu,pv,xy,uv⟩
    exact t d ⟨ne,_,_,_,_,e.mem hx,e.mem hy,e.mem hu,e.mem hv,px,py,pu,pv,
      (e.adj hx hy).mpr xy,fun q => uv ((e.adj hu hv).mp q)⟩

theorem hered_tw (k : Nat) : Hered (TW k) := by
  rintro G H ⟨p,h,m⟩ e
  exact ⟨_,fun _ _ i j q => e.inj i j (h _ _ (e.mem i) (e.mem j) q),pull_tw e m⟩

private def big (n i k x : Nat) := (x ≤ 2 ∧ x ≤ i) ∨ (5 ≤ x ∧ x ≤ i) ∨ n+5 ≤ x ∧ x < k
private def part (n i k x : Nat) := if (x ≤ 2 ∧ x ≤ i) ∨ (5 ≤ x ∧ x ≤ i) ∨ n+5 ≤ x ∧ x < k
  then 0 else if x = 4 then 3 else x
private def stage (n i k z : Nat) :=
  (i ≤ 2 ∧ k = n+5 ∧ z = 5) ∨
  (5 ≤ i ∧ i < n+4 ∧ i+n ≤ k ∧ k ≤ i+n+1 ∧ z = i+1) ∨
  (i = n+4 ∧ k = 2*n+4 ∧ z = 3)
private theorem zero : part n i k x = 0 ↔ big n i k x := by
  unfold part big
  (repeat' split) <;> omega
private theorem same (h : part n i k x = part n i k u) (g : part n i k x ≠ 0) :
    x = u ∨ (3 ≤ x ∧ x ≤ 4 ∧ 3 ≤ u ∧ u ≤ 4) := by
  unfold part at *
  (repeat' split at h) <;> (repeat' split at g) <;> omega

set_option maxHeartbeats 600000
private theorem outside (hn : 3 ≤ n) (s : stage n i k z)
    (hx : big n i k x) (hy : part n i k y ≠ 0) (h : part n i k y ≠ z) :
    (host n).E x y ↔ y = 2 ∨ n+5 ≤ y := by
  have ny := mt zero.mpr hy
  unfold big at hx ny
  unfold stage at s
  have skip : (i ≤ 2 → y ≠ 5) ∧ (5 ≤ i → i < n+4 → y ≠ i+1) ∧
      (i = n+4 → ¬ (3 ≤ y ∧ y ≤ 4)) := by
    unfold part at h
    (repeat' split at h) <;> (repeat' first | apply And.intro | intro) <;> omega
  constructor
  · intro e
    have := e.2
    unfold edges at this
    omega
  · rintro (rfl | m)
    · exact ⟨by omega,.inl (.inl ⟨by omega,.inl rfl⟩)⟩
    · exact ⟨by omega,.inl (.inr (.inr (.inr ⟨m,by omega⟩)))⟩
private theorem twins (hn : 3 ≤ n) (e : part n i k x = part n i k u) (g : part n i k x ≠ 0) :
    (host n).E x y ↔ (host n).E u y := by
  rcases same e g with rfl|a
  · exact Iff.rfl
  · have aux (b : Nat) (l : 3 ≤ b) (r : b ≤ 4) : (host n).E b y ↔ y = n+4 := by
      constructor
      · intro h
        have := h.2
        unfold edges at this
        omega
      · intro h
        exact ⟨by omega,.inl (.inr (.inl ⟨by omega,h⟩))⟩
    exact (aux x a.1 a.2.1).trans (aux u a.2.2.1 a.2.2.2).symm

private theorem flip : (host n).E x y ↔ (host n).E y x :=
  ⟨fun z => ⟨z.1.symm,z.2.symm⟩,fun z => ⟨z.1.symm,z.2.symm⟩⟩
private theorem uniform (hn : 3 ≤ n) (s : stage n i k z)
    (a : part n i k x = part n i k u) (b : part n i k y = part n i k v)
    (h : part n i k y ≠ 0)
    (m : (host n).E x y) (d : ¬ (host n).E u v) : part n i k x = 0 ∧ part n i k y = z := by
  have e : ¬ (host n).E u y := fun w => d (flip.mp ((twins hn b h).mp (flip.mp w)))
  have g : part n i k x = 0 := by
    by_cases q : part n i k x = 0
    · exact q
    · exact False.elim (e ((twins hn a q).mp m))
  refine ⟨g,?_⟩
  by_cases q : part n i k y = z
  · exact q
  exact False.elim (e ((outside hn s (zero.mp (a.symm.trans g)) h q).mpr
    ((outside hn s (zero.mp g) h q).mp m)))

private theorem ok (hn : 3 ≤ n) (s : stage n i k z) : Good (host n) 1 (part n i k) := by
  intro a
  refine ⟨[if a = 0 then z else 0],by simp,?_⟩
  rintro b ⟨ne,x,y,u,v,_,_,_,_,px,py,pu,pv,m,d⟩
  by_cases h : a = 0
  · have e := uniform hn s (px.trans pu.symm) (py.trans pv.symm) (by omega) m d
    simp [h,py.symm.trans e.2]
  · have e := uniform hn s (py.trans pv.symm) (px.trans pu.symm) (by omega) (flip.mp m)
      (fun q => d (flip.mp q))
    simp [h,py.symm.trans e.1]

private theorem advance {j l a : Nat} (hn : 3 ≤ n) (s : stage n i k z)
    (e : relab (part n i k) a 0 = part n j l)
    (h : Merges (host n) 1 (part n j l)) : Merges (host n) 1 (part n i k) :=
  .step (a:=a) (b:=0) (ok hn s) (e.symm ▸ h)
private theorem late (hn : 3 ≤ n) (m i : Nat) (lo : 5 ≤ i) (hi : i + m = n+4) :
    Merges (host n) 1 (part n i (i+n)) := by
  induction m generalizing i with
  | zero =>
    apply Merges.step (a:=3) (b:=0) (ok hn (z:=3) (by unfold stage; omega))
    apply Merges.done
    intro x y hx hy
    have final (v : Nat) (hv : (host n).V v) : relab (part n i (i+n)) 3 0 v = 0 := by
      change v < 2*n+4 at hv
      unfold relab part
      (repeat' split) <;> omega
    rw [final x hx,final y hy]
  | succ m ih =>
    apply advance (j:=i) (l:=i+n+1) (a:=i+n) hn (z:=i+1) (by unfold stage; omega)
    · funext x; unfold relab part; (repeat' split) <;> omega
    apply advance (j:=i+1) (l:=i+1+n) (a:=i+1) hn (z:=i+1) (by unfold stage; omega)
    · funext x; unfold relab part; (repeat' split) <;> omega
    exact ih _ (by omega) (by omega)

theorem host_tw (hn : 3 ≤ n) : TW 1 (host n) := by
  refine ⟨id,fun _ _ _ _ h => h,.step (a:=4) (b:=3) ?_ ?_⟩
  · intro a
    refine ⟨[],by simp,?_⟩
    rintro b ⟨_,x,y,u,v,_,_,_,_,px,py,pu,pv,m,d⟩
    simp only [id] at px py pu pv
    rw [px.trans pu.symm,py.trans pv.symm] at m
    contradiction
  have e : relab id 4 3 = part n 0 (n+5) := by
    funext x; simp only [relab,part,id]; (repeat' split) <;> omega
  rw [e]
  apply advance (j:=1) (l:=n+5) (a:=1) hn (z:=5) (by unfold stage; omega)
  · funext x; unfold relab part; (repeat' split) <;> omega
  apply advance (j:=2) (l:=n+5) (a:=2) hn (z:=5) (by unfold stage; omega)
  · funext x; unfold relab part; (repeat' split) <;> omega
  apply advance (j:=5) (l:=5+n) (a:=5) hn (z:=5) (by unfold stage; omega)
  · funext x; unfold relab part; (repeat' split) <;> omega
  exact late hn (n-1) _ (by decide) (by omega)
end SC.Width
