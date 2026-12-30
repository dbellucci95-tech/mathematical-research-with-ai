import GraphPaper.Co
import GraphPaper.Order
namespace SC.Width
open scoped Classical
noncomputable section

def Inc (f : Nat → Nat) := ∀ i j, i < j → f i < f j
theorem Inc.le {f : Nat → Nat} (h : Inc f) (i : Nat) : i ≤ f i := by
  induction i with
  | zero => omega
  | succ i ih => have := h i (i+1) (by omega); omega
theorem Inc.comp {f g : Nat → Nat} (a : Inc f) (b : Inc g) : Inc (fun i => f (g i)) :=
  fun i j h => a _ _ (b i j h)

theorem propagate {α : Type} (R : α → α → Prop) (t : ∀ i j k, R i j → R j k → R i k)
    (a : Nat → α) (h : ∀ i, R (a i) (a (i+1))) : ∀ i j, i < j → R (a i) (a j) := by
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro d
    by_cases q : i = j
    · exact q ▸ h j
    exact t _ _ _ (ih (by omega)) (h j)

theorem chain (R : Nat → Nat → Prop) (t : ∀ i j k, R i j → R j k → R i k)
    (w : ∀ f, Inc f → ∃ i j, i < j ∧ R (f i) (f j)) :
    ∃ f, Inc f ∧ ∀ i j, i < j → R (f i) (f j) := by
  have event : ∃ b, ∀ i, b ≤ i → ∀ m, ∃ j, m < j ∧ R i j := by
    apply Classical.byContradiction
    intro no
    have d (b : Nat) : ∃ i, b < i ∧ ∃ m, ∀ j, m < j → ¬ R i j := by
      obtain ⟨i,p⟩ := Classical.not_forall.mp (show ¬ ∀ i, b+1 ≤ i → ∀ m, ∃ j, m < j ∧ R i j
        from fun e => no ⟨b+1,e⟩)
      have hi : b+1 ≤ i := Classical.byContradiction fun z => p (fun e => False.elim (z e))
      obtain ⟨m,a⟩ := Classical.not_forall.mp (show ¬ ∀ m, ∃ j, m < j ∧ R i j from fun y => p (fun _ => y))
      exact ⟨i,hi,m,fun j u r => a ⟨j,u,r⟩⟩
    obtain ⟨g,bg⟩ := Classical.axiomOfChoice d
    obtain ⟨m,bm⟩ := Classical.axiomOfChoice (fun i => (bg i).2)
    let f : Nat → Nat := Nat.rec 0 (fun _ u => max (g u) (m u))
    have step (i : Nat) : f (i+1) = max (g (f i)) (m (f i)) := rfl
    have inc : Inc f := propagate (· < ·) (fun _ _ _ => Nat.lt_trans) f (by
      intro i; rw [step]; have := (bg (f i)).1; omega)
    have h (i j : Nat) (a : i < j) : g (f i) < g (f j) ∧ m (f i) < g (f j) := by
      have l : f (i+1) ≤ f j := by
        by_cases q : i+1 = j
        · rw [q]; exact Nat.le_refl _
        exact Nat.le_of_lt (inc (i+1) j (by omega))
      rw [step] at l
      have := (bg (f j)).1
      omega
    obtain ⟨i,j,a,r⟩ := w (fun x => g (f x)) (fun _ _ l => (h _ _ l).1)
    exact bm _ _ (h i j a).2 r
  obtain ⟨b,tb⟩ := event
  have d (i : Nat) : ∃ j, i < j ∧ (b ≤ i → R i j) := by
    by_cases z : b ≤ i
    · obtain ⟨j,u,v⟩ := tb i z i
      exact ⟨j,u,fun _ => v⟩
    exact ⟨i+1,by omega,fun x => False.elim (z x)⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice d
  let f : Nat → Nat := Nat.rec b (fun _ u => g u)
  have inc : Inc f := propagate (· < ·) (fun _ _ _ => Nat.lt_trans) f (fun i => (hg (f i)).1)
  have low (i : Nat) : b ≤ f i := by
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => exact Nat.le_of_lt (inc 0 (i+1) (by omega))
  exact ⟨f,inc,propagate R t f (fun i => (hg (f i)).2 (low i))⟩

def Cog (G : Graph) := Co G.V G.E
def Below (G H : Graph) := Nonempty (Emb G H)
def Bad (s : Nat → Graph) := (∀ i, Cog (s i)) ∧ ∀ i j, i < j → ¬ Below (s i) (s j)
theorem least {α : Type} (p : α → Prop) (w : α → Nat) (e : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → w x ≤ w y := by
  obtain ⟨x,h⟩ := e
  generalize he : w x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases a : ∃ y, p y ∧ w y < n
    · obtain ⟨y,u,v⟩ := a
      exact ih _ v y u rfl
    exact ⟨x,h,fun y v => Nat.le_of_not_gt (fun z => a ⟨y,v,he ▸ z⟩)⟩

theorem min_bad (e : ∃ s, Bad s) : ∃ s, Bad s ∧ ∀ n t, Bad t → (∀ i, i < n → t i = s i) →
    size (s n) ≤ size (t n) := by
  let B := {s : Nat → Graph // Bad s}
  let Keep (n : Nat) (s t : B) := ∀ i, i < n → t.val i = s.val i
  have step (n : Nat) (s : B) := least (Keep n s) (fun t => size (t.val n))
    ⟨s,fun _ _ => rfl⟩
  let next (n : Nat) (s : B) : B := Classical.choose (step n s)
  let f : Nat → B := Nat.rec ⟨e.choose,e.choose_spec⟩ next
  have h (n : Nat) : Keep n (f n) (f (n+1)) ∧ ∀ t, Keep n (f n) t →
      size ((f (n+1)).val n) ≤ size (t.val n) := Classical.choose_spec (step n (f n))
  let s := fun i => (f (i+1)).val i
  have stable (n i : Nat) (lt : i < n) : (f n).val i = s i := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases q : i = n
      · subst i; rfl
      exact ((h n).1 i (by omega)).trans (ih (by omega))
  refine ⟨s,⟨fun i => (f (i+1)).property.1 i,?_⟩,?_⟩
  · intro i j lt
    rw [←stable (j+1) i (by omega),←stable (j+1) j (by omega)]
    exact (f (j+1)).property.2 i j lt
  intro n t a g
  exact (h n).2 ⟨t,a⟩ (fun i l => (g i l).trans (stable n i l).symm)

theorem below_trans {G H K : Graph} (a : Below G H) (b : Below H K) : Below G K := by
  obtain ⟨e⟩ := a
  obtain ⟨f⟩ := b
  exact ⟨e.thenE f⟩

theorem child {s : Nat → Graph} (h : Bad s) (m : ∀ n t, Bad t → (∀ i, i < n → t i = s i) →
    size (s n) ≤ size (t n)) (c : Nat → Graph) (a : ∀ i, Cog (c i))
    (d : ∀ i, size (c i) < size (s i)) (e : ∀ i, Below (c i) (s i))
    (f : Nat → Nat) (inc : Inc f) : ∃ i j, i < j ∧ Below (c (f i)) (c (f j)) := by
  apply Classical.byContradiction
  intro no
  let n := f 0
  let t (i : Nat) := if i < n then s i else c (f (i-n))
  have b : Bad t := by
    constructor
    · intro i
      unfold t
      split
      · exact h.1 i
      exact a _
    intro i j lt
    unfold t
    split <;> split
    · exact h.2 i j lt
    · intro u
      have l : n ≤ f (j-n) := by
        by_cases q : j-n = 0
        · rw [q]; exact Nat.le_refl _
        exact Nat.le_of_lt (inc 0 (j-n) (by omega))
      exact h.2 i _ (by omega) (below_trans u (e _))
    · omega
    · exact fun q => no ⟨i-n,j-n,by omega,q⟩
  have v := m n t b (fun i l => if_pos l)
  simp only [t,Nat.lt_irrefl,if_false,Nat.sub_self] at v
  exact Nat.not_le_of_lt (d n) v
end
end SC.Width
