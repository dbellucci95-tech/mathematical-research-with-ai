import MonoConormal
noncomputable section
namespace Integral
open Mono Function
universe u
variable {A : Type u} {a b : A} {x y p s w : List A}

/-- A marked occurrence separates all pairs of external contexts. -/
def Separates (x y p s : List A) :=
  ∀ l t l' t', Rel x y (l++p) (l'++p) → Rel x y (s++t) (s++t') →
      Rel x y l l' ∧ Rel x y t t'

def mark (p s : List A) (v : Vert A) : Vert A := (v.1++p,PUnit.unit,s++v.2.2)

theorem lift_test (sep : Separates x y p s) (g : Vert A → ℤ)
    (hg : Respect (BasisRel x y) g) : ∃ f : Vert A → ℤ,
    Respect (BasisRel x y) f ∧ ∀ v, f (mark p s v) = g v := by
  classical
  let P (v : Vert A) := ∃ i, BasisRel x y (mark p s i) v
  let f (v : Vert A) := if h : P v then g h.choose else 0
  have eq (i v : Vert A) (h : BasisRel x y (mark p s i) v) : f v = g i := by
    have H : P v := ⟨i,h⟩
    rw [show f v = _ from dif_pos H]
    have K := H.choose_spec
    obtain ⟨l,r⟩ := sep _ _ _ _ (K.1.chain h.1.flip) (K.2.2.chain h.2.2.flip)
    exact hg _ _ ⟨l,Subsingleton.elim _ _,r⟩
  refine ⟨f,?_,fun v => eq v _ ⟨.same _,rfl,.same _⟩⟩
  intro i j h
  by_cases k : P i
  · have t := k.choose_spec
    exact (eq _ i t).trans
      (eq k.choose j ⟨t.1.chain h.1,t.2.1.trans h.2.1,t.2.2.chain h.2.2⟩).symm
  · have m : ¬ P j := by
      rintro ⟨u,t⟩
      exact k ⟨u,t.1.chain h.1.flip,t.2.1.trans h.2.1.symm,t.2.2.chain h.2.2.flip⟩
    simp [f,k,m]

theorem marked (hA : Listed A) (hp : a ∉ p) (hs : a ∉ s) (hw : a ∉ w)
    (side : (x = p ++ a::s ∧ y = w) ∨ (x = w ∧ y = p ++ a::s))
    (sep : Separates x y p s) : Ordinary x y := by
  apply ordinary_of_face x y hA
  intro c hc g hg
  obtain ⟨f,hf,eq⟩ := lift_test sep g hg
  have k := hc _ (letter_respects a f hf)
  rw [eval_bind,Lin.eval] at k
  have e (v : Vert A) : (path v.1 (p ++ a::s) v.2.2).eval (letterTest a f) = g v := by
    rw [path_split,path_missing hp,path,Lin.eval,path_missing hs,Lin.eval]
    simp [letterTest,← eq v,mark]
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have E (v : Vert A) : (face (p ++ a::s) y v).eval (letterTest a f) = g v := by
      rw [face,eval_sub,e,path_missing hw,sub_zero]
    rw [funext E] at k
    exact k
  · have E (v : Vert A) : (face x (p ++ a::s) v).eval (letterTest a f) = 0 - g v := by
      rw [face,eval_sub,e,path_missing hw]
    rw [funext E,eval_diff,eval_zero _ _ (fun _ => rfl)] at k
    rw [Lin.eval]
    omega

theorem special_marked (hA : Listed A) (hp : a ∉ p) (hs : a ∉ s)
    (side : (x = p ++ a::s ∧ y = []) ∨ (x = [] ∧ y = p ++ a::s)) : Ordinary x y := by
  apply marked hA hp hs (by simp : a ∉ ([] : List A)) side
  have H : Rel x y (p ++ a::s) [] := by
    have h : Rel x y x y := by simpa using Rel.step (x:=x) (y:=y) [] []
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.flip
  have L (l : List A) : Rel x y (l++p++a::s) l := by
    simpa [List.append_assoc] using rel_product (.same l) H
  have T (t : List A) : Rel x y ((p++[a])++(s++t)) t := by
    simpa [List.append_assoc] using rel_product H (.same t)
  intro l t l' t' h k
  exact ⟨(L l).flip.chain ((rel_product h (.same _)).chain (L l')),
    (T t).flip.chain ((rel_product (.same _) k).chain (T t'))⟩

theorem tail_fixed (c : A) (hx : ∀ t, x ≠ c::t) (hy : ∀ t, y ≠ c::t)
    (xn : x ≠ []) (yn : y ≠ []) (u v : List A) (h : Rel x y u v) :
    ∀ z, (∃ t, u = c::t ∧ Rel x y z t) ↔ ∃ t, v = c::t ∧ Rel x y z t := by
  induction h with
  | same => exact fun _ => Iff.rfl
  | flip _ ih => exact fun z => (ih z).symm
  | chain _ _ ih ih' => exact fun z => (ih z).trans (ih' z)
  | step l r =>
    intro z
    cases l with
    | nil =>
      cases x with
      | nil => contradiction
      | cons a xs =>
        cases y with
        | nil => contradiction
        | cons b ys =>
          have ha : a ≠ c := fun h => hx xs (by rw [h])
          have hb : b ≠ c := fun h => hy ys (by rw [h])
          simp [ha,hb]
    | cons a l =>
      simp only [List.cons_append,List.cons.injEq]
      constructor
      · rintro ⟨_,⟨h,rfl⟩,k⟩
        exact ⟨_,⟨h,rfl⟩,k.chain (.step _ _)⟩
      · rintro ⟨_,⟨h,rfl⟩,k⟩
        exact ⟨_,⟨h,rfl⟩,k.chain (.flip (.step _ _))⟩

theorem suffix_cancel (ha : a ∉ s) (hb : b ∉ s) (u v : List A)
    (side : (x = a::p ∧ y = b::w) ∨ (x = b::w ∧ y = a::p))
    (h : Rel x y (s++u) (s++v)) : Rel x y u v := by
  induction s with
  | nil => exact h
  | cons c s ih =>
    simp at ha hb
    have H : (∀ t, x ≠ c::t) ∧ (∀ t, y ≠ c::t) ∧ x ≠ [] ∧ y ≠ [] := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ha.1,hb.1]
    obtain ⟨t,eq,k⟩ := (tail_fixed c H.1 H.2.1 H.2.2.1 H.2.2.2 _ _ h (s++u)).mp
      ⟨_,rfl,.same _⟩
    rw [← (List.cons.inj eq).2] at k
    exact ih ha.2 hb.2 k

theorem nonspecial_marked (hA : Listed A) (ha : a ∉ s) (hb : b ∉ s) (hy : a ∉ b::w)
    (side : (x = a::s ∧ y = b::w) ∨ (x = b::w ∧ y = a::s)) : Ordinary x y := by
  apply marked hA (by simp : a ∉ ([] : List A)) ha hy side
  intro l t l' t' h k
  exact ⟨by simpa using h,suffix_cancel ha hb _ _ side k⟩
end Integral
