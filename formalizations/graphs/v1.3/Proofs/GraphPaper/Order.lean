import GraphPaper.Witness
import GraphPaper.Path
namespace SC
open scoped Classical
variable {G H K : Graph} {p : F} {C : Graph → Prop}
def identity (G : Graph) : Emb G G := ⟨id,id,fun _ _ h => h,fun _ _ => Iff.rfl⟩
def Emb.thenE (f : Emb G H) (g : Emb H K) : Emb G K where
  f := fun i => g.f (f.f i)
  mem := fun h => g.mem (f.mem h)
  inj := fun x y q => f.inj x y (g.inj (f.mem x) (f.mem y) q)
  adj := fun x y => (g.adj (f.mem x) (f.mem y)).trans (f.adj x y)

theorem order_exists (G : Graph) : ∃ n, HasOrder G n := by
  obtain ⟨k,h⟩ := G.bounded
  let l := (List.range k).filter (fun i => decide (G.V i))
  refine ⟨l.length,l,?_,?_,rfl⟩
  · exact List.Pairwise.filter _ List.nodup_range
  intro i
  simp only [l,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun x => ⟨h i x,x⟩⟩
noncomputable def size (G : Graph) := Classical.choose (order_exists G)
theorem order (G : Graph) : HasOrder G (size G) := Classical.choose_spec (order_exists G)
theorem uniq_order {n : Nat} (h : HasOrder G n) : n = size G := by
  obtain ⟨l,p,q,rfl⟩ := h
  obtain ⟨m,r,s,g⟩ := order G
  rw [←g]
  exact Nat.le_antisymm (count_le p (fun i t => (s i).mpr ((q i).mp t)))
    (count_le r (fun i t => (q i).mpr ((s i).mp t)))
theorem strict {S : Nat → Prop} (d : ∃ i, G.V i ∧ ¬ S i) :
    size (restrict G S) < size G := by
  obtain ⟨i,x,t⟩ := d
  obtain ⟨l,p,q,e⟩ := order (restrict G S)
  obtain ⟨m,r,s,g⟩ := order G
  have b : (i::l).Nodup := List.nodup_cons.mpr ⟨fun h => t ((q i).mp h).2,p⟩
  have w := count_le (k:=m) b (fun j y => (s j).mpr (by
    rcases List.mem_cons.mp y with rfl|a
    · exact x
    exact ((q j).mp a).1))
  rw [List.length_cons,e,g] at w
  exact w

theorem min_sub (G : Graph) (h : Sat G p) : ∃ H, SMinimal H p ∧ Nonempty (Emb H G) := by
  generalize he : size G = n
  induction n using Nat.strongRecOn generalizing G with
  | ind n ih =>
    by_cases q : ∀ S, Sat (restrict G S) p → ∀ i, G.V i → S i
    · exact ⟨G,⟨h,q⟩,⟨identity G⟩⟩
    obtain ⟨S,v⟩ := Classical.not_forall.mp q
    have u : Sat (restrict G S) p := Classical.byContradiction fun z => v (fun a => False.elim (z a))
    have f : ¬ ∀ i, G.V i → S i := fun b => v (fun _ => b)
    have d : ∃ i, G.V i ∧ ¬ S i := by
      obtain ⟨i,g⟩ := Classical.not_forall.mp f
      exact ⟨i,Classical.byContradiction fun z => g (fun j => False.elim (z j)),fun z => g (fun _ => z)⟩
    obtain ⟨H,t,⟨e⟩⟩ := ih _ (he ▸ strict d) _ u rfl
    exact ⟨H,t,⟨e.thenE (inc G S)⟩⟩
def Maintains (C : Graph → Prop) (p : F) :=
  ∀ G H, C G → C H → Emb G H → Sat G p → Sat H p
theorem min_bound (c : Hered C) (h : Maintains C p) (e : Emb G H)
    (t : C H) (q : Sat G p) (m : SMinimal H p) : size H ≤ size G := by
  let S := fun i => ∃ j, G.V j ∧ e.f j = i
  have g : Sat (restrict H S) p := h G _ (c t e) (c t (inc H S))
    ⟨e.f,fun {i} x => ⟨e.mem x,i,x,rfl⟩,e.inj,e.adj⟩ q
  obtain ⟨l,n,v,w⟩ := order H
  obtain ⟨r,_,y,z⟩ := order G
  have eq : (r.map e.f).length = r.length := List.length_map _
  rw [←w,←z,←eq]
  apply count_le n
  intro i u
  obtain ⟨j,a,b⟩ := m.2 S g i ((v i).mp u)
  exact List.mem_map.mpr ⟨j,(y j).mpr a,b⟩
end SC
