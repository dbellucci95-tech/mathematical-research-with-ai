import MonoidPaper.Elimination

/-! A direct bimodule injection for a matched initial block ending
in a final single marked letter. The principal example is ababa = 1. -/
namespace Mono.Paired
universe u
variable {A : Type u} {a b : A} {x y w p u v : List A}

/-- 'paired a b p' means p consists of copies of ab and letters outside {a,b}. -/
inductive Blocks (a b : A) : List A → Prop
 | nil : Blocks a b []
 | pair {p} : Blocks a b p → Blocks a b (a::b::p)
 | other {i p} : i ≠ a → i ≠ b → Blocks a b p → Blocks a b (i::p)

variable [DecidableEq A]
def test (a b : A) (u v : List A) (g : Vert A → Int) (z : Edge A) : Int :=
  if z.2.1 = a then g (z.1++v,PUnit.unit,z.2.2)
  else if z.2.1 = b then -g (z.1++u++v,PUnit.unit,b::z.2.2)
  else 0

theorem test_respects {g : Vert A → Int} (hg : Respect (BasisRel x y) g)
    (a b : A) (u v : List A) : Respect (BasisRel x y) (test a b u v g) := by
  intro i j k
  unfold test
  rw [k.2.1]
  split
  · exact hg _ _ ⟨rel_product k.1 (.same _),rfl,k.2.2⟩
  split
  · exact congrArg Neg.neg (hg _ _
      ⟨rel_product (rel_product k.1 (.same _)) (.same _),rfl,rel_product (.same [b]) k.2.2⟩)
  rfl

theorem blocks_zero {g : Vert A → Int} (hg : Respect (BasisRel x y) g)
    (ne : a ≠ b) (inv : Rel x y (a::u) []) (v : List A)
    (h : Blocks a b p) (l t : List A) : (path l p t).eval (test a b u v g) = 0 := by
  induction h generalizing l with
  | nil => rfl
  | @pair p _ ih =>
    simp only [path,Lin.eval,ih]
    have eq : Rel x y (l++[a]++u++v) (l++v) := by
      simpa [List.append_assoc] using rel_product (rel_product (.same l) inv) (.same v)
    simp only [test,if_pos rfl,if_neg ne.symm,List.cons_append]
    rw [hg (l++[a]++u++v,PUnit.unit,b::(p++t)) (l++v,PUnit.unit,b::(p++t)) ⟨eq,rfl,.same _⟩]
    simp <;> omega
  | other ka kb _ ih =>
    rw [path,Lin.eval,ih,Lin.eval]
    simp [test,ka,kb]

theorem paired_injective (ne : a ≠ b) (h : Blocks a b p)
    (i : Rel x y (a::u) []) (j : Rel x y (p++v) [])
    (side : (x = p++[a] ∧ y = []) ∨ (x = [] ∧ y = p++[a])) :
    FaceInjective x y := by
  intro c hc g hg
  have K := hc _ (test_respects hg a b u v)
  rw [eval_bind,Lin.eval] at K
  have eq (z : Vert A) : (path z.1 (p++[a]) z.2.2).eval (test a b u v g) = g z := by
    rcases z with ⟨l,⟨⟩,t⟩
    rw [path_split,blocks_zero hg ne i v h]
    simp only [path,Lin.eval,test,if_pos rfl,List.nil_append,Int.zero_add,Int.add_zero]
    exact hg _ _ ⟨by simpa using rel_product (.same l) j,rfl,.same _⟩
  rcases side with ⟨e,f⟩|⟨e,f⟩
  · have E (z : Vert A) : (face x y z).eval (test a b u v g) = g z := by
      unfold face; rw [eval_sub,e,f,eq,path,Lin.eval,Int.sub_zero]
    rw [funext E] at K
    exact K
  · have E (z : Vert A) : (face x y z).eval (test a b u v g) = 0 - g z := by
      unfold face; rw [eval_sub,e,f,eq,path,Lin.eval]
    rw [funext E,eval_diff,eval_zero _ _ (fun _ => rfl)] at K
    rw [Lin.eval]
    omega

theorem paired_resolution (ha : Listed A) (ne : a ≠ b)
    (h : Blocks a b p) (init : p = a::w)
    (side : (x = p++[a] ∧ y = []) ∨ (x = [] ∧ y = p++[a])) :
    FreeInfinity x y := by
  have main : Rel x y (p++[a]) [] := by
    have H : Rel x y x y := by simpa using Rel.step (x:=x) (y:=y) [] []
    rcases side with ⟨e,f⟩|⟨e,f⟩
    · simpa only [e,f] using H
    · simpa only [e,f] using H.flip
  exact resolution_two ha (paired_injective ne h (u:=w++[a])
    (by simpa only [init,List.cons_append] using main) main side)

theorem ababa (ha : Listed A) (ne : a ≠ b) :
    FreeInfinity [a,b,a,b,a] [] ∧ FreeInfinity [] [a,b,a,b,a] := by
  have h : Blocks a b [a,b,a,b] := .pair (.pair .nil)
  exact ⟨paired_resolution ha ne h rfl (.inl ⟨rfl,rfl⟩),
     paired_resolution ha ne h rfl (.inr ⟨rfl,rfl⟩)⟩
end Mono.Paired
