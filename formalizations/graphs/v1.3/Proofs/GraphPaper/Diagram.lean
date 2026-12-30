import GraphPaper.Order
namespace SC
open scoped Classical
variable {G H : Graph} {p : F} {C : Graph → Prop} {l : List Nat} {b : Nat}

theorem close_ex (l r : List Nat) (q : F) : (exs l q).scope r = q.scope (l.reverse ++ r) := by
  induction l generalizing r with
  | nil => simp [exs]
  | cons i l ih =>
    change (exs l q).scope (i::r) = _
    rw [ih]
    simp

theorem unpack (l : List Nat) (r : Env) (t : (exs l p).eval G r) :
    ∃ w, p.eval G w ∧ (∀ i, i ∈ l → G.V (w i)) ∧ ∀ i, i ∉ l → w i = r i := by
  induction l generalizing r with
  | nil => exact ⟨r,t,by simp,fun _ _ => rfl⟩
  | cons i l ih =>
    change ∃ v, G.V v ∧ (exs l p).eval G (put r i v) at t
    obtain ⟨v,h,s⟩ := t
    obtain ⟨w,e,j,k⟩ := ih _ s
    refine ⟨w,e,?_,?_⟩
    · intro a ha
      by_cases z : a ∈ l
      · exact j a z
      have := (List.mem_cons.mp ha).resolve_right z
      rw [k a z]; simpa [put,this] using h
    · intro a ha
      simp only [List.mem_cons,not_or] at ha
      rw [k a ha.2]; simp [put,ha.1]

theorem pack (l : List Nat) (r w : Env) (h : p.eval G w)
    (a : ∀ i, i ∈ l → G.V (w i)) (c : ∀ i, i ∉ l → w i = r i) : (exs l p).eval G r := by
  induction l generalizing r with
  | nil =>
    have e : w = r := funext (fun i => c i (by simp))
    exact e ▸ h
  | cons i l ih =>
    refine ⟨w i,a i (by simp),ih (put r i (w i)) (fun j u => a j (by simp [u])) ?_⟩
    intro j u
    by_cases q : j = i
    · simp [put,q]
    simp [put,q,c j (by simp [q,u])]

def Matches (A : List F) (G : Graph) (r : Env) (H : Graph) (w : Env) :=
  ∀ a, a ∈ A → (a.eval G r ↔ a.eval H w)
theorem diagram (A : List F) (L : List Nat) (h : ∀ a, a ∈ A → a.rank = 0 ∧ a.scope L = true)
    (P : Graph → Env → Prop) :
    ∃ q : F, q.rank = 0 ∧ q.scope L = true ∧
      ∀ G r, q.eval G r ↔ ∃ H w, P H w ∧ Matches A G r H w := by
  induction A generalizing P with
  | nil =>
    by_cases e : ∃ H w, P H w
    · obtain ⟨H,w,t⟩ := e
      exact ⟨.top,rfl,rfl,fun _ _ => ⟨fun _ => ⟨H,w,t,by simp [Matches]⟩,fun _ => True.intro⟩⟩
    exact ⟨.neg .top,rfl,rfl,fun _ _ => ⟨fun t => False.elim (t True.intro),
      fun ⟨H,w,s,_⟩ _ => e ⟨H,w,s⟩⟩⟩
  | cons a A ih =>
    have u := h a (by simp)
    have v := ih (fun q t => h q (by simp [t]))
    obtain ⟨x,hx,cx,mx⟩ := v (fun H w => P H w ∧ a.eval H w)
    obtain ⟨y,hy,cy,my⟩ := v (fun H w => P H w ∧ ¬ a.eval H w)
    refine ⟨.disj (.conj a x) (.conj (.neg a) y),
      by simp [F.rank,u.1,hx,hy],by simp [F.scope,u.2,cx,cy],?_⟩
    intro G r
    simp only [F.eval,mx,my]
    constructor
    · rintro (⟨t,H,w,⟨p,s⟩,m⟩|⟨t,H,w,⟨p,s⟩,m⟩) <;> refine ⟨H,w,p,?_⟩ <;>
        intro q g <;> rcases List.mem_cons.mp g with rfl|b
      · simp [t,s]
      · exact m _ b
      · simp [t,s]
      · exact m _ b
    · rintro ⟨H,w,p,m⟩
      have e := m a (by simp)
      have t : Matches A G r H w := fun q h => m q (by simp [h])
      by_cases z : a.eval G r
      · exact .inl ⟨z,H,w,⟨p,e.mp z⟩,t⟩
      exact .inr ⟨z,H,w,⟨p,mt e.mpr z⟩,t⟩

def atoms (b : Nat) := (List.range b).flatMap (fun i =>
  (List.range b).flatMap (fun j => [F.eq i j,F.edge i j]))

theorem atoms_ok (b : Nat) (a : F) (h : a ∈ atoms b) :
    a.rank = 0 ∧ a.scope ((List.range b).reverse ++ []) = true := by
  simp [atoms] at h
  obtain ⟨i,u,j,v,rfl|rfl⟩ := h <;> simp [F.rank,F.scope,List.contains_iff_mem,u,v]

def Sample (C : Graph → Prop) (p : F) (b : Nat) (G : Graph) (w : Env) :=
  C G ∧ Sat G p ∧ (∀ i, i < b → G.V (w i)) ∧ ∀ x, G.V x → ∃ i, i < b ∧ w i = x

theorem realize {r w : Env} (s : Sample C p b H w) (a : ∀ i, i < b → G.V (r i))
    (h : Matches (atoms b) G r H w) : Nonempty (Emb H G) := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (show ∀ x, ∃ i, H.V x → i < b ∧ w i = x from by
    intro x; by_cases e : H.V x
    · obtain ⟨i,t⟩ := s.2.2.2 x e
      exact ⟨i,fun _ => t⟩
    exact ⟨0,fun j => False.elim (e j)⟩)
  refine ⟨⟨fun x => r (f x),fun hx => a _ (hf _ hx).1,?_,?_⟩⟩
  · intro x y hx hy g
    obtain ⟨i,u⟩ := hf x hx
    obtain ⟨j,v⟩ := hf y hy
    have e : w (f x) = w (f y) := (h (.eq (f x) (f y)) (by simp [atoms,i,j])).mp g
    exact u.symm.trans (e.trans v)
  · intro x y hx hy
    obtain ⟨i,u⟩ := hf x hx
    obtain ⟨j,v⟩ := hf y hy
    have e := h (.edge (f x) (f y)) (by simp [atoms,i,j])
    simpa [F.eval,u,v] using e

theorem covered (G : Graph) (h : size G ≤ b) (t : ∃ v, G.V v) :
    ∃ r : Env, (∀ i, i < b → G.V (r i)) ∧ ∀ x, G.V x → ∃ i, i < b ∧ r i = x := by
  obtain ⟨l,_,u,d⟩ := order G
  obtain ⟨v,hv⟩ := t
  refine ⟨fun i => if q : i < l.length then l[i] else v,?_,?_⟩
  · intro i _
    by_cases q : i < l.length
    · simp [q]; exact (u _).mp (List.getElem_mem q)
    simp [q,hv]
  intro x hx
  obtain ⟨i,y,z⟩ := List.mem_iff_getElem.mp ((u x).mpr hx)
  exact ⟨i,by omega,by simp [y,z]⟩

theorem criterion (hc : Hered C) (hm : Maintains C p) :
    (∃ q, ExistsFO q ∧ ∀ G, C G → (Sat G p ↔ Sat G q)) ↔
      ∃ b, ∀ G n, C G → SMinimal G p → HasOrder G n → n ≤ b := by
  refine ⟨bounded_of_ex hc,?_⟩
  rintro ⟨b,hb⟩
  by_cases nil : ∃ H, C H ∧ Sat H p ∧ ¬ ∃ x, H.V x
  · obtain ⟨H,c,s,d⟩ := nil
    have e (G : Graph) : Emb H G :=
      ⟨id,fun {i} x => False.elim (d ⟨i,x⟩),fun _ _ h => h,fun {i} _ x => False.elim (d ⟨_,x⟩)⟩
    exact ⟨.top,⟨rfl,[],.top,rfl,rfl⟩,fun G g => ⟨fun _ => True.intro,fun _ => hm H G c g (e G) s⟩⟩
  obtain ⟨q,hq,cq,dq⟩ := diagram _ _ (atoms_ok b) (Sample C p b)
  refine ⟨exs (List.range b) q,⟨by rw [Closed,close_ex]; exact cq,_,_,hq,rfl⟩,?_⟩
  intro G c
  constructor
  · intro h
    obtain ⟨H,u,⟨e⟩⟩ := min_sub G h
    have ch := hc c e
    have non : ∃ v, H.V v := Classical.byContradiction fun t => nil ⟨H,ch,u.1,t⟩
    obtain ⟨w,a,z⟩ := covered H (hb H _ ch u (order H)) non
    let r : Env := fun i => if i < b then e.f (w i) else 0
    have m (i : Nat) (j : i < b) : r i = e.f (w i) := if_pos j
    refine pack _ _ r ((dq G r).mpr ⟨H,w,⟨ch,u.1,a,z⟩,?_⟩) ?_ ?_
    · intro t ht
      simp [atoms] at ht
      obtain ⟨i,hi,j,hj,rfl|rfl⟩ := ht
      · simp only [F.eval,m i hi,m j hj]
        exact ⟨e.inj (a _ hi) (a _ hj),congrArg e.f⟩
      simp only [F.eval,m i hi,m j hj]
      exact e.adj (a _ hi) (a _ hj)
    · intro i hi
      have j := List.mem_range.mp hi
      rw [m i j]; exact e.mem (a _ j)
    intro i hi
    simp [r,mt List.mem_range.mpr hi]
  intro h
  obtain ⟨r,t,v,_⟩ := unpack _ _ h
  obtain ⟨H,w,a,s⟩ := (dq G r).mp t
  obtain ⟨e⟩ := realize a (fun i j => v i (List.mem_range.mpr j)) s
  exact hm H G a.1 c e a.2.1
end SC
