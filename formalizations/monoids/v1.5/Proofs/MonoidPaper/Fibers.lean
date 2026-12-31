import MonoidPaper.CombinedSpec
import MonoidPaper.BaseChange
namespace Mono
set_option autoImplicit false
universe u
variable {E T U : Type u}

open scoped Classical in
noncomputable def proj (e : E) (i : E × T) : Lin T :=
  if i.1 = e then .gen i.2 else .zero
def atFrame (e : E) (a : T) : Lin (E × T) := .gen (e,a)
def indexedMap (F : T → Lin U) (i : E × T) := (F i.2).bind (atFrame i.1)

theorem proj_map (e : E) (F : T → Lin U) (z : Lin (E × T)) :
    EqLin Eq ((z.bind (indexedMap F)).bind (proj e)) ((z.bind (proj e)).bind F) := by
  intro g _
  simp only [eval_bind,indexedMap]
  apply eval_equiv
  rintro ⟨i,a⟩
  by_cases k : i = e
  · subst i
    simp [proj,atFrame,Lin.eval]
  · simp only [proj,atFrame,Lin.eval]
    simp only [if_neg k,Lin.eval]
    exact eval_zero _ _ (by simp)

theorem proj_respects {R : T → T → Prop} (e : E) (g : T → Int) (hg : Respect R g) :
    Respect (fun a b : E × T => a.1 = b.1 ∧ R a.2 b.2) (fun i => (proj e i).eval g) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,h⟩
  change i = j at k
  subst j
  by_cases k : i = e <;> simp [proj,Lin.eval,k,hg a b h]

def Supported (z : Lin (E × T)) (l : List E) : Prop :=
  ∀ g : E × T → Int, (∀ a, a.1 ∈ l → g a = 0) → z.eval g = 0

theorem finite_support (z : Lin (E × T)) : ∃ l, Supported z l := by
  induction z with
  | zero => exact ⟨[],fun _ _ => rfl⟩
  | gen a => exact ⟨[a.1],fun _ h => h _ (by simp)⟩
  | add _ _ p q =>
    obtain ⟨l,h⟩ := p
    obtain ⟨s,k⟩ := q
    refine ⟨l++s,?_⟩
    intro g hg
    rw [Lin.eval,h g (fun a ha => hg _ (List.mem_append.mpr (.inl ha))),
        k g (fun a ha => hg _ (List.mem_append.mpr (.inr ha))),Int.add_zero]
  | neg _ p =>
    obtain ⟨l,h⟩ := p
    exact ⟨l,by intro g hg; rw [Lin.eval,h g hg,Int.neg_zero]⟩

theorem sum_fibers (P : Lin (E × T) → Prop)
    (zero : P .zero) (add : ∀ a b, P a → P b → P (.add a b))
    (eqv : ∀ a b, P a → EqLin Eq a b → P b)
    (z : Lin (E × T)) (h : ∀ e, P ((z.bind (proj e)).bind (atFrame e))) : P z := by
  classical
  obtain ⟨l,s⟩ := finite_support z
  suffices ∀ g : E × T → Lin (E × T),
      (∀ a, a.1 ∉ l → g a = .zero) →
      (∀ e, (∀ t, g (e,t) = .gen (e,t)) ∨ (∀ t, g (e,t) = .zero)) →
      P (z.bind g) by
    let g := fun a : E × T => if a.1 ∈ l then Lin.gen a else .zero
    have hg : P (z.bind g) := this g (by intro a k; simp [g,k])
      (by intro e; by_cases k : e ∈ l <;> simp [g,k])
    apply eqv _ _ hg
    intro f _
    have k := s (fun a => (g a).eval f - f a) (by intro a ha; simp [g,ha,Lin.eval])
    rw [eval_diff] at k
    rw [eval_bind]
    exact Int.sub_eq_zero.mp k
  clear s
  induction l with
  | nil =>
    intro g hg _
    apply eqv _ _ zero
    intro f _
    rw [eval_bind,Lin.eval]
    exact (eval_zero _ _ (by intro a; rw [hg a (by simp),Lin.eval])).symm
  | cons e l ih =>
    intro g hg k
    rcases k e with hit|miss
    · let g' := fun a : E × T => if a.1 = e then .zero else g a
      have aux : P (z.bind g') := by
        apply ih
        · intro a ha
          by_cases y : a.1 = e
          · simp [g',y]
          · simp [g',y,hg a (by simp [y,ha])]
        · intro i
          by_cases y : i = e
          · right; simp [g',y]
          · simpa only [g',if_neg y] using k i
      apply eqv _ _ (add _ _ (h e) aux)
      intro f _
      simp only [Lin.eval,eval_bind,atFrame]
      have id : (fun a => (g a).eval f) =
          fun a => (proj e a).eval (fun t => f (e,t)) - (-(g' a).eval f) := by
        funext a
        rcases a with ⟨i,t⟩
        by_cases y : i = e <;> simp [g',proj,y,Lin.eval,hit]
      rw [id,eval_diff]
      have neg (w : Lin (E × T)) :
          w.eval (fun a => -(g' a).eval f) = -w.eval (fun a => (g' a).eval f) := by
        induction w <;> simp_all only [Lin.eval] <;> omega
      rw [neg]
      omega
    · apply ih g _ k
      rintro ⟨i,t⟩ ha
      by_cases y : i = e
      · subst i; exact miss t
      · exact hg _ (by simp [y,show i ∉ l from ha])
end Mono
