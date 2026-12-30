import GraphPaper.Expressions
import GraphPaper.Partitions
import GraphPaper.P4
import GraphPaper.Bridge

namespace SC
open Width
/- A finite simple graph on any type admits the model used here. An enumeration
can have repeats and can be empty. Edges away from the support are immaterial. -/
universe u
theorem finite_presentation {α : Type u} (L : List α) (all : ∀ a, a ∈ L)
    (E : α → α → Prop) (sym : ∀ x y, E x y → E y x) (loop : ∀ x, ¬ E x x) :
    ∃ (G : Graph) (f : α → Nat), (∀ x y, f x = f y → x = y) ∧
      (∀ i, G.V i ↔ ∃ x, f x = i) ∧ (∀ x y, G.E (f x) (f y) ↔ E x y) := by
  have pick (x : α) : ∃ i, ∃ h : i < L.length, L[i]'h = x :=
    List.mem_iff_getElem.mp (all x)
  obtain ⟨f,w⟩ := Classical.axiomOfChoice pick
  have inj (x y : α) (h : f x = f y) : x = y := by
    obtain ⟨a,u⟩ := w x
    obtain ⟨b,v⟩ := w y
    rw [←u,←v]
    have step : ∀ i j (a : i < L.length) (b : j < L.length), i = j → L[i] = L[j] := by
      rintro i j _ _ rfl
      rfl
    exact step _ _ a b h
  let G : Graph := {
    V := fun i => ∃ x, f x = i
    E := fun i j => ∃ x y, f x = i ∧ f y = j ∧ E x y
    bounded := ⟨L.length,by rintro _ ⟨x,rfl⟩; exact (w x).choose⟩
    symm := by rintro _ _ _ _ ⟨x,y,a,b,e⟩; exact ⟨y,x,b,a,sym x y e⟩
    loop := by
      rintro _ _ ⟨x,y,a,b,e⟩
      exact loop y (inj x y (a.trans b.symm) ▸ e) }
  refine ⟨G,f,inj,fun _ => Iff.rfl,fun x y => ⟨?_,fun e => ⟨x,y,rfl,rfl,e⟩⟩⟩
  rintro ⟨u,v,a,b,e⟩
  rwa [←inj u x a,←inj v y b]

theorem paper_main : Closed phi ∧ phi.rank ≤ 7 ∧ Global phi ∧
    ∀ n, 3 ≤ n → HasOrder (host n) (2*n+4) ∧ SMinimal (host n) phi ∧
      (∀ lin, ExpressionWidth 3 lin (host n) ∧ ∀ k, k < 3 → ¬ ExpressionWidth k lin (host n)) ∧
      Contractions (host n) 1 Eq ∧ (∀ k, k < 1 → ¬ Contractions (host n) k Eq) := by
  refine ⟨logic.1,logic.2.1,global_phi,?_⟩
  intro n hn
  obtain ⟨x,y,z⟩ := exact_widths hn
  exact ⟨host_order n, syntactic_minimal hn,fun lin =>
    ⟨cw_expression_iff.mp (x lin).1,fun k h => mt cw_expression_iff.mpr ((x lin).2 k h)⟩,
    tw_partition_iff.mp y,fun k h => mt tw_partition_iff.mpr (z k h)⟩

theorem expression_class (k : Nat) (lin : Bool) : ExpressionWidth k lin = CW k lin :=
  funext fun _ => propext cw_expression_iff.symm
theorem partition_class (k : Nat) : (fun G => Contractions G k Eq) = TW k :=
  funext fun _ => propext tw_partition_iff.symm

theorem paper_thresholds :
    (∀ k, k < 3 → ∀ lin, EP (ExpressionWidth k lin)) ∧
    EP (fun G => Contractions G 0 Eq) ∧
    ¬ EP (ExpressionWidth 3 true) ∧ ¬ EP (ExpressionWidth 3 false) ∧
    ¬ EP (fun G => Contractions G 1 Eq) ∧
    ¬ EP (fun G => ExpressionWidth 3 true G ∧ Contractions G 1 Eq) := by
  have pair : (fun G => ExpressionWidth 3 true G ∧ Contractions G 1 Eq) =
      (fun G => CW 3 true G ∧ TW 1 G) :=
    funext fun G => propext (and_congr cw_expression_iff.symm tw_partition_iff.symm)
  rw [pair,partition_class,partition_class,expression_class,expression_class]
  exact ⟨fun k h lin => by rw [expression_class]; exact thresholds.1 k h lin,
    thresholds.2,failures⟩

theorem width_zero_empty {G : Graph} (e : ¬ ∃ i, G.V i) :
    (∀ lin, ExpressionWidth 0 lin G) ∧ Contractions G 0 Eq :=
  ⟨fun _ => Or.inl e,.done (fun i _ h _ => False.elim (e ⟨i,h⟩))⟩
theorem no_zero_label {G : Graph} {lin : Bool} (h : ExpressionWidth 0 lin G) :
    ¬ ∃ i, G.V i := by
  rintro ⟨i,v⟩
  obtain ⟨l,s⟩ := (cw_normal ⟨i,v⟩).mp (cw_expression_iff.mpr h)
  exact Nat.not_lt_zero _ (s.valid.2.1 i v)
end SC
