import GraphPaper.Defs
namespace SC
variable {G H : Graph} {s a t u v y m : Nat} {l : List (Nat × Nat)}
def inc (G : Graph) (S : Nat → Prop) : Emb (restrict G S) G :=
  ⟨id, fun h => h.1, fun _ _ h => h, fun _ _ => Iff.rfl⟩
theorem mapP (f : Emb G H) (p : P G s a t) : P H (f.f s) (f.f a) (f.f t) := by
  obtain ⟨hs,ha,ht,sa,st,at',⟨r,b,z,hr,hb,hz,sr,ab,e1,e2,e3,e4,n1,n2,zs,za,zr,zb,ez,nrz⟩,
    ts,ta,⟨i,j,k,hi,hj,hk,ij,ik,jk,ti,tj,tk,nij,nik,njk⟩⟩ := p
  have ne {i j : Nat} (h : G.V i) (g : G.V j) (d : i ≠ j) := mt (f.inj h g) d
  have nn {i j : Nat} (h : G.V i) (g : G.V j) (d : ¬G.E i j) := mt (f.adj h g).mp d
  exact ⟨f.mem hs, f.mem ha, f.mem ht, ne hs ha sa, ne hs ht st, ne ha ht at',
    ⟨_,_,_,f.mem hr,f.mem hb,f.mem hz,ne hs hr sr,ne ha hb ab,
    (f.adj hs ha).mpr e1,(f.adj ha hr).mpr e2,(f.adj hr hb).mpr e3,(f.adj hb hs).mpr e4,
    nn hs hr n1,nn ha hb n2,ne hz hs zs,ne hz ha za,ne hz hr zr,ne hz hb zb,
    (f.adj hs hz).mpr ez,nn hr hz nrz⟩, nn ht hs ts, nn ht ha ta,
    ⟨_,_,_,f.mem hi,f.mem hj,f.mem hk,ne hi hj ij,ne hi hk ik,ne hj hk jk,
     (f.adj ht hi).mpr ti,(f.adj ht hj).mpr tj,(f.adj ht hk).mpr tk,
     nn hi hj nij,nn hi hk nik,nn hj hk njk⟩⟩
theorem mapY (f : Emb G H) (hs : G.V s) (ha : G.V a) (m : Y G s a y) :
    Y H (f.f s) (f.f a) (f.f y) :=
  ⟨f.mem m.1,(f.adj hs m.1).mpr m.2.1,(f.adj ha m.1).mpr m.2.2⟩
theorem mapX (f : Emb G H) (hs : G.V s) (ha : G.V a) (m : X G s a u) :
    X H (f.f s) (f.f a) (f.f u) :=
  ⟨f.mem m.1, fun h => m.2 ⟨m.1,(f.adj hs m.1).mp h.2.1,(f.adj ha m.1).mp h.2.2⟩⟩
theorem mapD (f : Emb G H) (hs : G.V s) (ha : G.V a) (d : D G s a u v y) :
    D H (f.f s) (f.f a) (f.f u) (f.f v) (f.f y) := by
  obtain ⟨hu,hv,hy,e,h,n⟩ := d
  exact ⟨mapX f hs ha hu,mapX f hs ha hv,mapY f hs ha hy,(f.adj hu.1 hv.1).mpr e,
    (f.adj hu.1 hy.1).mpr h,mt (f.adj hv.1 hy.1).mp n⟩
theorem pullA (f : Emb G H) (hs : G.V s) (ha : G.V a) (ht : G.V t)
    (h : A H (f.f s) (f.f a) (f.f t)) : A G s a t := by
  refine ⟨fun _ hy e => h.1 _ (mapY f hs ha hy) ((f.adj ht hy.1).mpr e),?_,?_⟩
  · intro i j k l hi hj hk hl ij dk dl
    apply f.inj hk.1 hl.1
    apply h.2.1 _ _ _ _ (mapX f hs ha hi) (mapX f hs ha hj) (mapY f hs ha hk)
      (mapY f hs ha hl) ((f.adj hi.1 hj.1).mpr ij)
    · rwa [f.adj hi.1 hk.1, f.adj hj.1 hk.1]
    · rwa [f.adj hi.1 hl.1, f.adj hj.1 hl.1]
  · rintro k i j ⟨v,d⟩ ⟨w,e⟩
    exact f.inj d.2.1.1 e.2.1.1 (h.2.2 _ _ _ ⟨_,mapD f hs ha d⟩ ⟨_,mapD f hs ha e⟩)

theorem exactLoss (h : A G s a t) (e : D G s a u v y) (q : Y G s a m) :
    G.E u m ↔ m = y ∨ G.E v m := by
  obtain ⟨xu,xv,hy,uv,uy,vy⟩ := e
  have one := h.2.1 u v m y xu xv q hy uv
  have uniq : ¬(G.E u m ↔ G.E v m) → m = y :=
    fun d => one d (fun p => vy (p.mp uy))
  by_cases z : m = y
  · subst m; simp [uy]
  · have eq := Classical.byContradiction (mt uniq z)
    simp [z, eq]

theorem route_build (h : A G s a t) (b : B G s a t)
    (out : u ≠ t → ∃ w, Step G s a u w)
    (L : List Nat) (pool : ∀ m, Y G s a m → G.E u m → m ∈ L) :
    ∃ l, Route G s a t u l := by
  induction len : L.length using Nat.strongRecOn generalizing L u with
  | ind n ih =>
    by_cases q : u = t
    · subst u; exact ⟨[],.done⟩
    obtain ⟨v,y,d⟩ := out q
    have mem := pool _ d.2.2.1 d.2.2.2.2.1
    have lt : (L.erase y).length < n := by
      have := List.length_erase_of_mem mem
      have pos := List.length_pos_of_mem mem
      omega
    obtain ⟨_,r⟩ := ih _ lt (u:=v) (fun ne => b.2 _ ne ⟨_,y,d⟩) (L.erase y)
      (fun m hm e => (List.mem_erase_of_ne (show m ≠ y from fun eq => d.2.2.2.2.2 (eq ▸ e))).mpr
         (pool m hm ((exactLoss h d hm).mpr (.inr e)))) rfl
    exact ⟨_,.next d r⟩

theorem losses (h : A G s a t) (r : Route G s a t u l) (m : Nat) :
    m ∈ l.map Prod.fst ↔ Y G s a m ∧ G.E u m := by
  induction r with
  | done => simp only [List.map_nil,List.not_mem_nil,false_iff]; exact fun q => h.1 _ q.1 q.2
  | @next u v y l d _ ih =>
    simp only [List.map_cons,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨hy,e⟩)
      · exact ⟨d.2.2.1,d.2.2.2.2.1⟩
      · exact ⟨hy,(exactLoss h d hy).mpr (.inr e)⟩
    · rintro ⟨hy,e⟩
      exact ((exactLoss h d hy).mp e).imp_right fun a => ⟨hy,a⟩

theorem old_adj (h : A G s a t) (r : Route G s a t u l) (q : Y G s a m)
    (w : v ∈ u :: l.map Prod.snd) (e : G.E v m) : G.E u m := by
  induction r with
  | done => simp at w; exact w ▸ e
  | next d _ ih =>
    rcases List.mem_cons.mp w with eq|w
    · exact eq ▸ e
    · exact (exactLoss h d q).mpr (.inr (ih w))

theorem simple_route (h : A G s a t) (r : Route G s a t u l) :
    (u :: l.map Prod.snd).Nodup ∧ (l.map Prod.fst).Nodup := by
  induction r with
  | done => simp
  | next d r ih =>
    exact ⟨List.nodup_cons.mpr ⟨fun a => d.2.2.2.2.2 (old_adj h r d.2.2.1 a d.2.2.2.2.1),ih.1⟩,
      List.nodup_cons.mpr ⟨fun a => d.2.2.2.2.2 ((losses h r _).mp a).2,ih.2⟩⟩

theorem route_entry (r : Route G s a t u l) (w : (m,v) ∈ l) :
    (∃ i, D G s a i v m) ∧ (v ≠ t → ∃ j, Step G s a v j) := by
  induction r with
  | done => contradiction
  | next d r ih =>
    rcases List.mem_cons.mp w with eq|w
    · cases eq
      refine ⟨⟨_,d⟩,?_⟩
      intro vt
      cases r with
      | done => contradiction
      | next e _ => exact ⟨_,_,e⟩
    exact ih w
theorem on_route (h : A G s a t) (r : Route G s a t s l)
    (d : D G s a u v y) : (y,v) ∈ l := by
  have q := d.2.2.1
  obtain ⟨⟨m,w⟩,hw,eq⟩ := List.mem_map.mp ((losses h r y).mpr ⟨q,q.2.1⟩)
  change m = y at eq
  subst m
  have e := h.2.2 _ _ _ ⟨_,d⟩ (route_entry r hw).1
  exact e.symm ▸ hw

theorem path_lemma : PathSpec := by
  intro G s a t _ h b
  obtain ⟨n,hn⟩ := G.bounded
  obtain ⟨l,r⟩ := route_build (u := s) h b (fun _ => b.1) (List.range n)
    (fun m q _ => List.mem_range.mpr (hn m q.1))
  refine ⟨l,r,(simple_route h r).1,(simple_route h r).2,fun m =>
    (losses h r m).trans ⟨And.left,fun q => ⟨q,q.2.1⟩⟩,?_⟩
  intro v
  constructor
  · intro w
    obtain ⟨⟨m,j⟩,hj,e⟩ := List.mem_map.mp w
    change j = v at e
    subst j
    obtain ⟨i,d⟩ := (route_entry r hj).1
    exact ⟨i,m,d⟩
  · rintro ⟨i,m,d⟩
    exact List.mem_map.mpr ⟨_,on_route h r d,rfl⟩
theorem route_image (f : Emb G H) (p : P G s a t) (r : Route G s a t u l) :
    Route H (f.f s) (f.f a) (f.f t) (f.f u) (l.map fun q => (f.f q.1, f.f q.2)) := by
  induction r with
  | done => exact .done
  | next d _ ih => exact .next (mapD f p.1 p.2.1 d) ih

theorem preservation : PresSpec := by
  rintro G H f ⟨s,a,t,p,imp⟩
  refine ⟨_,_,_,mapP f p,?_⟩
  intro h
  have g := pullA f p.1 p.2.1 p.2.2.1 h
  have b := imp g
  obtain ⟨j,m,d⟩ := b.1
  refine ⟨⟨_,_,mapD f p.1 p.2.1 d⟩,?_⟩
  rintro v vt ⟨i,y,e⟩
  obtain ⟨_,r,_⟩ := path_lemma G s a t p g b
  exact (route_entry (route_image f p r) (on_route h (route_image f p r) e)).2 vt
end SC
