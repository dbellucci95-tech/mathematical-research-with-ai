import GraphPaper.Widths
namespace SC.Width
open scoped Classical
variable {k n : Nat} {lin : Bool} {V : Vert} {l : Lab} {E : Edge}

theorem pull {G H : Graph} (e : Emb G H) (h : Builds k lin V l E) :
    Builds k lin (fun i => G.V i ∧ V (e.f i)) (fun i => l (e.f i))
      (fun i j => E (e.f i) (e.f j)) := by
  induction h with
  | base s m r =>
    exact .base (fun _ _ i j => e.inj i.1 j.1 (s _ _ i.2 j.2)) (fun _ i => m _ i.2) (fun _ i => r _ i.2)
  | join _ a b ne ih => exact .join ih a b ne
  | rename _ a b ih => exact .rename ih a b
  | ext _ u v w ih => exact .ext ih (fun _ => and_congr_right fun _ => u _) (fun _ x => v _ x.2) (fun _ _ x y => w _ _ x.2 y.2)
  | @union U V l m E F _ _ dis lin' ih jh =>
    apply Builds.ext (.union ih jh (fun _ i j => dis _ i.2 j.2) (by
      intro q
      rcases lin' q with a|a
      · exact .inl (fun _ _ i j => e.inj i.1 j.1 (a _ _ i.2 j.2))
      · exact .inr (fun _ _ i j => e.inj i.1 j.1 (a _ _ i.2 j.2))))
    · intro i; exact and_or_left.symm
    · intro i h; simp [h.1]
    · intro i j h g; simp [h.1,g.1]
theorem hered_cw (k : Nat) (lin : Bool) : Hered (CW k lin) := by
  rintro G H ⟨l,h⟩ e
  exact ⟨_,.ext (pull e h) (fun _ => ⟨And.left,fun g => ⟨g,e.mem g⟩⟩)
    (fun _ _ => rfl) (fun _ _ x y => e.adj x y)⟩

private theorem add {x : Nat} {W : Vert} {m : Lab} (allOld newTip : Bool)
    (h : Builds 3 lin V l (host n).E)
    (old : ∀ i, V i → l i ≤ 1) (fresh : ¬ V x)
    (set : ∀ i, W i ↔ V i ∨ i = x)
    (col : ∀ i, V i → m i = if newTip then 0 else l i)
    (tip : m x = if newTip then 1 else 0)
    (new : ∀ i, V i → ((host n).E i x ↔ l i = 1 ∨ allOld = true)) :
    Builds 3 lin W m (host n).E := by
  let L : Lab := fun i => if V i then l i else 2
  let U := fun i => V i ∨ i = x
  let D := fun i j => (V i ∧ V j ∧ (host n).E i j ∨ i = x ∧ j = x ∧ False) ∨ Join L 1 2 i j
  have sm : Small (fun i => i = x) := fun _ _ i j => i.trans j.symm
  have a : Builds 3 lin U L D :=
    .join (.union h (.base sm (fun _ _ => by decide) (fun _ _ => id))
      (fun _ g e => fresh (e ▸ g)) (fun _ => .inr sm)) (by decide) (by decide) (by decide)
  have b : Builds 3 lin U L (fun i j => D i j ∨ (allOld = true ∧ Join L 0 2 i j)) := by
    cases allOld
    · simp only [Bool.false_eq_true,false_and,or_false]; exact a
    · simp only [true_and]; exact .join a (by decide) (by decide) (by decide)
  have c : Builds 3 lin W L (host n).E := by
    refine .ext b (fun i => (set i).symm) (fun _ _ => rfl) ?_
    intro i j hi hj
    rcases (set i).mp hi with hi|rfl <;> rcases (set j).mp hj with hj|rfl
    · have a := old i hi
      have b := old j hj
      simp only [D,L,Join,hi,hj,if_true]
      have m : l i ≠ 2 := by omega
      have k : l j ≠ 2 := by omega
      simp [m,k]
    · have a := old i hi
      cases allOld <;> simp [D,L,Join,hi,fresh,new i hi]
      all_goals omega
    · have a := old j hj
      have eq : (host n).E i j ↔ (host n).E j i :=
        ⟨fun z => ⟨z.1.symm,z.2.symm⟩,fun z => ⟨z.1.symm,z.2.symm⟩⟩
      rw [eq]
      cases allOld <;> simp [D,L,Join,hj,fresh,new j hj]
      all_goals omega
    · simp [D,L,Join,fresh,host]
  cases newTip
  · refine .ext (.rename (a:=2) (b:=0) c (by decide) (by decide)) (fun _ => Iff.rfl) ?_
      (fun _ _ _ _ => Iff.rfl)
    intro i hi
    rcases (set i).mp hi with hi|rfl
    · have a := old i hi
      simp [relab,L,hi,col i hi,show l i ≠ 2 by omega]
    · simp [relab,L,fresh,tip]
  · refine .ext (.rename (a:=2) (b:=1) (.rename (a:=1) (b:=0) c (by decide) (by decide))
      (by decide) (by decide)) (fun _ => Iff.rfl) ?_ (fun _ _ _ _ => Iff.rfl)
    intro i hi
    rcases (set i).mp hi with hi|rfl
    · have a := old i hi
      simp [relab,L,hi,col i hi]
      by_cases q : l i = 1
      · simp [q]
      · simp [show l i = 0 by omega]
    · simp [relab,L,fresh,tip]
set_option maxHeartbeats 600000
private def active (n i v : Nat) := v ≤ 2 ∨ (5 ≤ v ∧ v ≤ i) ∨ (n+5 ≤ v ∧ v < i+n)
private def one (i v : Nat) := if v = i then 1 else 0
private theorem ones (i v : Nat) : one i v ≤ 1 := by unfold one; split <;> decide
private theorem start (hn : 3 ≤ n) : Builds 3 lin (active n 5) (one 5) (host n).E := by
  have two : Builds 3 lin (fun i => i < 2) (fun _ => 1) (host n).E := by
    have single (x : Nat) : Builds 3 lin (fun i => i = x) (fun _ => 1) (fun _ _ => False) :=
      .base (fun _ _ h g => h.trans g.symm) (fun _ _ => by decide) (fun _ _ => id)
    refine .ext (.union (single 0) (single 1) (by intro i h; omega)
      (fun _ => .inl (fun _ _ h g => h.trans g.symm))) (by intro i; omega) (by simp) ?_
    intro i j hi hj
    simp [host,edges]
    omega
  have three : Builds 3 lin (fun i => i ≤ 2) (fun i => if i < 2 then 1 else 0) (host n).E := by
    refine add (x := 2) false false two (by simp) (by decide)
      (by intro i; omega) (by intro i h; simp [h]) (by decide) ?_
    intro i h
    simp [host,edges]
    omega
  refine add (x := 5) false true three ?_ (by decide) ?_ ?_ (by decide) ?_
  · intro i _; split <;> decide
  · intro i; unfold active; omega
  · intro i h; simp [one,show i ≠ 5 by omega]
  · intro i h
    by_cases q : i < 2 <;> simp [q,host,edges] <;> omega
private theorem phase (hn : 3 ≤ n) (i : Nat) (lo : 5 ≤ i) (hi : i ≤ n+4) :
    Builds 3 lin (active n i) (one i) (host n).E := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i+1 = 5
    · rw [e]; exact start hn
    have prev := ih (by omega) (by omega)
    have mid : Builds 3 lin (fun j => active n i j ∨ j = i+n) (one i) (host n).E := by
      refine add (x := i+n) true false prev (fun v _ => ones i v)
        (by unfold active; omega) (fun _ => Iff.rfl) (by simp)
        (by simp [one,show i+n ≠ i by omega]) ?_
      intro j hj
      unfold active at hj
      simp only [or_true]
      refine iff_true_intro ⟨by omega,.inl (.inr (.inr (.inr ⟨by omega,?_⟩)))⟩
      omega
    refine add (x := i+1) false true mid (fun v _ => ones i v)
      (by unfold active; omega) (by intro j; unfold active; omega) ?_ (by simp [one]) ?_
    · intro j hj
      unfold active at hj
      simp [one,show j ≠ i+1 by omega]
    · intro j hj
      unfold active at hj
      simp [one,host,edges]
      omega

theorem host_cw (hn : 3 ≤ n) : CW 3 lin (host n) := by
  have h : Builds 3 lin (fun i => i < 2*n+4 ∧ i ≠ 4) (one (n+4)) (host n).E := by
    refine add (x := 3) false false (phase (lin:=lin) hn (n+4) (by omega) (by omega))
      (fun v _ => ones _ v) (by unfold active; omega) (by intro j; unfold active; omega)
      (by simp) (by simp [one]) ?_
    intro j hj
    unfold active at hj
    simp [host,edges,one]
    omega
  refine ⟨one (n+4), add (x:=4) false false h (fun v _ => ones _ v) (by simp)
    (by intro j; simp only [host]; omega) (by simp) (by simp [one];omega) ?_⟩
  intro j hj
  simp [host,edges,one]
  omega
end SC.Width
