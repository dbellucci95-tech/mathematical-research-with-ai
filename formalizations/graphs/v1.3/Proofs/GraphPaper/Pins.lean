import GraphPaper.Path
namespace SC.Pins
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {n : Nat}
private abbrev Adj (n i j : Nat) := (host n).E i j
private theorem sym {i j : Nat} (h : Adj n i j) : Adj n j i :=
  ⟨Ne.symm h.1, h.2.symm⟩
private theorem up {i j : Nat} (h : edges n i j) (ne : i ≠ j) : Adj n i j := ⟨ne,.inl h⟩
private theorem interior {u v : Nat} (_hn : 3 ≤ n) (hu : 6 ≤ u) (hu' : u < n+4)
    (e : Adj n u v) : v = u-1 ∨ v = u+1 ∨ u + n ≤ v := by
  have t := e.2
  unfold edges at t
  omega
private theorem last {u v : Nat} (hn : 3 ≤ n) (hu : u = n+4) (hv : v < 2*n+4)
    (e : Adj n u v) : v = 3 ∨ v = 4 ∨ v = n+3 := by
  have t := e.2
  unfold edges at t
  omega
private theorem leaf {u v : Nat} (hn : 3 ≤ n) (hu : 3 ≤ u) (h : u ≤ 4)
    (e : Adj n u v) : v = n+4 := by
  have t := e.2
  unfold edges at t
  omega
private theorem clique {u v w : Nat} (_hn : 3 ≤ n) (hu : 6 ≤ u) (lt : u < n+4)
    (hne : v ≠ w) (a : v = u-1 ∨ u+n ≤ v) (b : w = u-1 ∨ u+n ≤ w) :
    Adj n v w := by
  rcases a with rfl|a <;> rcases b with rfl|b
  · contradiction
  · exact up (.inr (.inr (.inr ⟨by omega,.inr (.inl ⟨by omega,by omega,by omega⟩)⟩))) hne
  · exact sym (up (.inr (.inr (.inr ⟨by omega,.inr (.inl ⟨by omega,by omega,by omega⟩)⟩))) hne.symm)
  · by_cases h : v < w
    · exact up (.inr (.inr (.inr ⟨by omega,.inr (.inr ⟨by omega,h⟩)⟩))) hne
    · exact sym (up (.inr (.inr (.inr ⟨by omega,.inr (.inr ⟨by omega,by omega⟩)⟩))) hne.symm)
private theorem isp {u v w : Nat} (hn : 3 ≤ n) (hu : 6 ≤ u) (lt : u < n+4)
    (ev : Adj n u v) (ew : Adj n u w) (hne : v ≠ w) (hno : ¬ Adj n v w) :
    v = u+1 ∨ w = u+1 := by
  have a := interior hn hu lt ev
  have b := interior hn hu lt ew
  by_cases hv : v = u+1
  · exact .inl hv
  by_cases hw : w = u+1
  · exact .inr hw
  exact False.elim (hno (clique hn hu lt hne (by omega) (by omega)))

private theorem strip (hn : 3 ≤ n) (C : Nat → Prop)
    (hc : ∀ u, C u → u < 2*n+4 ∧
      ∃ v w, C v ∧ C w ∧ Adj n u v ∧ Adj n u w ∧ v ≠ w ∧ ¬ Adj n v w) :
    ∀ u, C u → u ≤ 2 ∨ u = 5 ∨ n+5 ≤ u := by
  have noleaf (u : Nat) (cu : C u) : u ≤ 2 ∨ 5 ≤ u := by
    obtain ⟨_, v,w,_,_,ev,ew,ne,_⟩ := hc u cu
    by_cases h : 3 ≤ u ∧ u ≤ 4
    · exact False.elim (ne ((leaf hn h.1 h.2 ev).trans (leaf hn h.1 h.2 ew).symm))
    omega
  have cap (k u : Nat) (cu : C u) (hu : 6 ≤ u) (hu' : u ≤ n+4) : u+k ≤ n+4 := by
    induction k generalizing u with
    | zero => exact hu'
    | succ k ih =>
      obtain ⟨_, v,w,cv,cw,ev,ew,ne,no⟩ := hc u cu
      have lt : u < n+4 := by
        by_cases e : u = n+4
        · have hv := last hn e (hc v cv).1 ev
          have hw := last hn e (hc w cw).1 ew
          have fv := noleaf v cv
          have fw := noleaf w cw
          omega
        omega
      rcases isp hn hu lt ev ew ne no with h|h
      · have := ih v cv (by omega) (by omega)
        omega
      · have := ih w cw (by omega) (by omega)
        omega
  intro u cu
  have := noleaf u cu
  by_cases h : 6 ≤ u ∧ u ≤ n+4
  · have := cap n u cu h.1 h.2
    omega
  omega
private theorem toMarker {u v : Nat} (hu : u ≤ 2 ∨ u = 5 ∨ n+5 ≤ u)
    (hv : n+5 ≤ v) (huv : u ≠ v) (hn : 3 ≤ n) : Adj n u v := by
  rcases hu with hu|hu|hu
  · exact up (.inr (.inr (.inr ⟨hv, .inl hu⟩))) huv
  · exact up (.inr (.inr (.inr ⟨hv, .inr (.inl ⟨by omega, by omega, by omega⟩)⟩))) huv
  · by_cases h : u < v
    · exact up (.inr (.inr (.inr ⟨hv, .inr (.inr ⟨hu, h⟩)⟩))) huv
    · exact sym (up (.inr (.inr (.inr ⟨hu, .inr (.inr ⟨hv, by omega⟩)⟩))) huv.symm)

private theorem opp {u v : Nat} (hn : 3 ≤ n)
    (hu : u ≤ 2 ∨ u = 5 ∨ n+5 ≤ u) (hv : v ≤ 2 ∨ v = 5 ∨ n+5 ≤ v)
    (huv : u ≠ v) (no : ¬ Adj n u v) :
    (u ≤ 1 ∧ v ≤ 1) ∨ ((u = 2 ∨ u = 5) ∧ (v = 2 ∨ v = 5)) := by
  have nu : ¬ n+5 ≤ u := fun h => no (sym (toMarker hv h huv.symm hn))
  have nv : ¬ n+5 ≤ v := fun h => no (toMarker hu h huv hn)
  have f : ¬ (u < 2 ∧ (v = 2 ∨ v = 5)) := fun h => no (up (.inl h) huv)
  have g : ¬ (v < 2 ∧ (u = 2 ∨ u = 5)) := fun h => no (sym (up (.inl h) huv.symm))
  omega

private theorem ea {u z : Nat} (hn : 3 ≤ n) (hu : u ≤ 1) (e : Adj n u z) :
    z = 2 ∨ z = 5 ∨ n+5 ≤ z := by
  have t := e.2
  unfold edges at t
  omega
theorem square {s a r b : Nat} (hn : 3 ≤ n)
    (hs : s < 2*n+4) (ha : a < 2*n+4) (hr : r < 2*n+4) (hb : b < 2*n+4)
    (sr : s ≠ r) (ab : a ≠ b)
    (sa : Adj n s a) (ar : Adj n a r) (rb : Adj n r b) (bs : Adj n b s)
    (nsr : ¬ Adj n s r) (nab : ¬ Adj n a b) :
    (s ≤ 1 ∧ r ≤ 1 ∧ (a = 2 ∨ a = 5) ∧ (b = 2 ∨ b = 5)) ∨
    ((s = 2 ∨ s = 5) ∧ (r = 2 ∨ r = 5) ∧ a ≤ 1 ∧ b ≤ 1) := by
  let C := fun u => u = s ∨ u = a ∨ u = r ∨ u = b
  have cs : C s := .inl rfl
  have ca : C a := .inr (.inl rfl)
  have cr : C r := .inr (.inr (.inl rfl))
  have cb : C b := .inr (.inr (.inr rfl))
  have h := strip hn C (by
    intro u hu
    rcases hu with h|h|h|h <;> subst u
    · exact ⟨hs,a,b,ca,cb,sa,sym bs,ab,nab⟩
    · exact ⟨ha,s,r,cs,cr,sym sa,ar,sr,nsr⟩
    · exact ⟨hr,a,b,ca,cb,sym ar,rb,ab,nab⟩
    · exact ⟨hb,s,r,cs,cr,bs,sym rb,sr,nsr⟩)
  have hsr := opp hn (h _ cs) (h _ cr) sr nsr
  have hab := opp hn (h _ ca) (h _ cb) ab nab
  rcases hsr with hsr|hsr
  · have e := ea hn hsr.1 sa
    left
    omega
  · have e := sa.1
    have e' := ar.1
    right
    omega

private theorem pinStart {s a r b z : Nat} (hn : 3 ≤ n)
    (hs : s < 2*n+4) (ha : a < 2*n+4) (hr : r < 2*n+4) (hb : b < 2*n+4)
    (sr : s ≠ r) (ab : a ≠ b)
    (sa : Adj n s a) (ar : Adj n a r) (rb : Adj n r b) (bs : Adj n b s)
    (nsr : ¬ Adj n s r) (nab : ¬ Adj n a b) (sz : Adj n s z) (nrz : ¬ Adj n r z) (zr : z ≠ r) :
    s = 5 ∧ r = 2 ∧ z = 6 ∧ a ≤ 1 ∧ b ≤ 1 := by
  have q := square hn hs ha hr hb sr ab sa ar rb bs nsr nab
  have small : s ≤ 2 ∨ s = 5 := by omega
  have near : z ≤ 2 ∨ z = 5 ∨ z = 6 ∨ n+5 ≤ z := by
    have e := sz.2
    unfold edges at e
    omega
  have low : ¬ n+5 ≤ z := fun h => nrz (toMarker (by omega) h zr.symm hn)
  have short : ¬ (r < 2 ∧ (z = 2 ∨ z = 5)) := fun h => nrz (up (.inl h) zr.symm)
  have short' : ¬ (z < 2 ∧ (r = 2 ∨ r = 5)) := fun h => nrz (sym (up (.inl h) zr))
  rcases q with q|q
  · have := ea hn q.1 sz
    omega
  · have e := sz.2
    unfold edges at e
    omega

private theorem pinEnd {a t i j k : Nat} (hn : 3 ≤ n) (st : t ≠ 5) (ns : ¬ Adj n t 5)
    (ha : a ≤ 1) (na : ¬ Adj n t a) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ti : Adj n t i) (tj : Adj n t j) (tk : Adj n t k)
    (nij : ¬ Adj n i j) (nik : ¬ Adj n i k) (njk : ¬ Adj n j k) : t = n+4 := by
  have lo : ¬ t ≤ 1 := fun h => ns (up (.inl ⟨by omega, .inr rfl⟩) (by omega))
  have two : ¬ t = 2 := fun h => na (sym (up (.inl ⟨by omega, .inl h⟩) (by omega)))
  have hi : ¬ n+5 ≤ t := fun h => ns (sym (toMarker (.inr (.inl rfl)) h (by omega) hn))
  have noleaf : ¬ t ≤ 4 := fun h =>
    ij ((leaf hn (by omega) h ti).trans (leaf hn (by omega) h tj).symm)
  by_cases lt : t < n+4
  · have a1 := isp hn (by omega) lt ti tj ij nij
    have a2 := isp hn (by omega) lt ti tk ik nik
    have a3 := isp hn (by omega) lt tj tk jk njk
    omega
  omega

theorem pin {G : Graph} (hn : 3 ≤ n)
    (sub : ∀ q, G.V q → q < 2*n+4) (eq : G.E = (host n).E)
    {s a t : Nat} (p : P G s a t) :
    s = 5 ∧ a ≤ 1 ∧ t = n + 4 ∧ (∀ q, q ≤ 5 → G.V q) ∧ G.V 6 := by
  obtain ⟨hs,ha,_,_,st,_,⟨r,b,z,hr,hb,hz,sr,ab,sa,ar,rb,bs,nsr,nab,_,_,zr,_,sz,nrz⟩,
    ns,na,⟨i,j,k,hi,hj,hk,ij,ik,jk,ti,tj,tk,nij,nik,njk⟩⟩ := p
  rw [eq] at sa ar rb bs nsr nab sz nrz ns na ti tj tk nij nik njk
  obtain ⟨rfl,rfl,rfl,ha',hb'⟩ := pinStart hn (sub _ hs) (sub _ ha)
    (sub _ hr) (sub _ hb) sr ab sa ar rb bs nsr nab sz nrz zr
  have ht := pinEnd hn st.symm ns ha' na ij ik jk ti tj tk nij nik njk
  refine ⟨rfl,ha',ht,?_,hz⟩
  have c := last hn ht (sub _ hi) ti
  have d := last hn ht (sub _ hj) tj
  have e := last hn ht (sub _ hk) tk
  intro q hq
  by_cases q' : q = 3 ∨ q = 4
  · have l : q = i ∨ q = j ∨ q = k := by omega
    rcases l with rfl|rfl|rfl <;> assumption
  have l : q = a ∨ q = b ∨ q = 2 ∨ q = 5 := by omega
  rcases l with rfl|rfl|rfl|rfl <;> assumption
end SC.Pins
