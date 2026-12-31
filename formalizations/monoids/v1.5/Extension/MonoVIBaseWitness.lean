import MonoVIBaseSpecial

/-! Live tests against the inherited exclusions and the new sufficient
conditions. The residual witness is a test of the boundary, not a
counterexample to the theorem. -/
namespace Integral.BaseTests
set_option autoImplicit false
open Mono Mono.Power

def relA : List Bool := [true,false,true,false,true]
def relB : List Bool := [true,true]
def relC : List Bool := [true,true,false,false,true,true]
def relD : List Bool := [true,false,true,false,false,true,false,true]

theorem old_domain {x : List Bool} (long : 1 < x.length)
    (cnt : ∀ a, x.count a ≠ 1) (border : Seals [true] x)
    {φ : Bool → ℤ} (e : wt φ x = 0) {i : Bool} (pos : φ i ≠ 0) :
    Unresolved x [] ∧ ¬NoOverlap.Applicable x [] := by
  have ne : x ≠ [] := fun h => by rw [h] at long; exact (by decide : ¬1 < 0) long
  have H (a : Bool) (p q : List Bool) (m : a ∉ p) (n : a ∉ q) (u : x = p++a::q) :
      False := by
    apply cnt a
    rw [u,List.count_append,List.count_eq_zero_of_not_mem m,List.count_cons_self,
      List.count_eq_zero_of_not_mem n]
  let F (n : ℕ) := word x [] (List.replicate n i)
  have lin (n : ℕ) : wt φ (List.replicate n i) = (n : ℤ) * φ i := by
    induction n with
    | zero => simp [wt]
    | succ n ih => rw [List.replicate_succ,wt,ih]; simp [add_mul,add_comm]
  have inj : Function.Injective F := by
    intro n m h
    have s : Side x 0 x [] := .inl ⟨by simp [pw],rfl⟩
    have j := wt_rel s e ((word_eq x []).mp h)
    rw [lin,lin] at j
    exact Int.ofNat_inj.mp (mul_right_cancel₀ pos j)
  have ns : ¬Subsingleton Bool := fun h => Bool.false_ne_true (@Subsingleton.elim _ h false true)
  refine ⟨⟨⟨ne,.inr (.inl rfl),?_⟩,ns,?_,?_⟩,?_⟩
  · rintro ⟨a,w,na,⟨u,_⟩|⟨_,u⟩⟩
    · rw [u] at long
      exact (by decide : ¬1 < 1) long
    · simp at u
  · exact fun h => by
      letI := h
      exact (Infinite.of_injective F inj).not_finite h
  · rintro ⟨a,p,q,w,m,n,_,⟨u,_⟩|⟨_,u⟩,_⟩
    · exact H a p q m n u
    · simp at u
  · rintro (⟨u,_⟩|⟨_,b⟩)
    · exact Nat.not_le.mpr long (u [true] border)
    · simp only [List.length_nil] at b
      omega

theorem ababa_live : Unresolved relA [] ∧ ¬NoOverlap.Applicable relA [] ∧ Ordinary relA [] := by
  have h := old_domain (x:=relA) (by decide) (by decide)
    ⟨by decide,by decide,by decide⟩ (φ:=fun i => if i then 2 else -3)
    (by decide) (i:=true) (by decide)
  exact ⟨h.1,h.2,ordinary_of_free (Paired.ababa ⟨[true,false],by decide⟩
    (by decide : true ≠ false)).1⟩

theorem aa_live : Unresolved relB [] ∧ ¬NoOverlap.Applicable relB [] ∧ Ordinary relB [] := by
  have h := old_domain (x:=relB) (by decide) (by decide)
    ⟨by decide,by decide,by decide⟩ (φ:=fun i => if i then 0 else 1)
    (by decide) (i:=false) (by decide)
  exact ⟨h.1,h.2,ordinary_of_free (Power.aa ⟨[true,false],by decide⟩ true).1⟩

theorem aabbaa : Extreme relC := by
  refine ⟨fun i => if i then 1 else -2,[true,true],false,[false,true,true],rfl,by decide,?_⟩
  intro r t e
  have len := congrArg List.length e
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  have E : r = relC.take r.length := by
    change relC = _ at e
    rw [e]
    simp
  have L : r.length = 0 ∨ r.length = 1 ∨ r.length = 2 ∨ r.length = 3 ∨
      r.length = 4 ∨ r.length = 5 := by omega
  rcases L with d|d|d|d|d|d <;> rw [d] at E <;> rw [E] at e ⊢ <;>
    decide

theorem aabbaa_powers (n : ℕ) : Ordinary (pw relC (n+1)) [] :=
  ordinary_of_free (extreme_power ⟨[true,false],by decide⟩
    (k:=n) (.inl ⟨rfl,rfl⟩) aabbaa)

theorem relD_primitive : Primitive relD := by
  refine ⟨by decide,?_⟩
  rintro ⟨r,m,e⟩
  have ne : r ≠ [] := by
    intro u
    have empty (n : Nat) : pw ([] : List Bool) n = [] := by
      induction n with
      | zero => rfl
      | succ _ ih => rw [pw,ih]; rfl
    exact (by decide : relD ≠ []) (by rw [e,u,empty])
  have suf : r <:+ relD := ⟨pw r (m+1),by rw [pw_snoc,e]⟩
  rw [pw,pw] at e
  have E : r = relD.take r.length := by rw [e];simp
  have z : r++r <+: relD := ⟨pw r m,by rw [List.append_assoc];exact e.symm⟩
  have len := z.length_le
  rw [List.length_append] at len
  change r.length + r.length ≤ 8 at len
  have d := List.length_pos_iff.mpr ne
  have L : r.length = 1 ∨ r.length = 2 ∨ r.length = 3 ∨ r.length = 4 := by omega
  have C : r++r <+: relD ∧ r <:+ relD := ⟨z,suf⟩
  rcases L with h|h|h|h <;> rw [h] at E <;> rw [E] at C <;> revert C <;> decide

theorem relD_not_extreme : ¬Extreme relD := by
  rintro ⟨φ,p,a,q,e,h⟩
  have d := h.1
  rw [← e] at d
  simp only [relD,wt] at d
  have S (r t : List Bool) (k : relD = r++a::t) : r = p ∨ wt φ r < wt φ p :=
    h.2 r t (e.symm.trans k)
  have E : p = relD.take p.length := by rw [e];simp
  have len := congrArg List.length e
  rw [List.length_append,List.length_cons] at len
  change 8 = _ at len
  have L : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 ∨ p.length = 3 ∨
      p.length = 4 ∨ p.length = 5 ∨ p.length = 6 ∨ p.length = 7 := by omega
  rcases L with i|i|i|i|i|i|i|i <;> rw [i] at E <;> rw [E] at e S <;>
    simp [relD] at e <;> have j := e.1 <;> subst a
  · have t := S [true,false] [false,false,true,false,true] rfl
    simp [relD,wt] at t
    omega
  · have t := S [true,false,true] [false,true,false,true] rfl
    simp [relD,wt] at t
    omega
  · have t := S [] [false,true,false,false,true,false,true] rfl
    simp [relD,wt] at t
    omega
  · have t := S [true] [true,false,false,true,false,true] rfl
    simp [relD,wt] at t
    omega
  · have t := S [true,false,true,false,false,true] [true] rfl
    simp [relD,wt] at t
    omega
  · have t := S [true,false,true,false,false,true,false] [] rfl
    simp [relD,wt] at t
    omega
  · have t := S [true,false,true,false] [true,false,true] rfl
    simp [relD,wt] at t
    omega
  · have t := S [true,false,true,false,false] [false,true] rfl
    simp [relD,wt] at t
    omega

theorem equal_count {a b : Bool} (ne : a ≠ b) {p : List Bool}
    (h : Paired.Blocks a b p) : p.count a = p.count b := by
  induction h with
  | nil => rfl
  | pair h ih => simp [List.count_cons,ne,ne.symm,ih]
  | other k l h ih => simp [List.count_cons,k,l,Ne.symm k,Ne.symm l,ih]

theorem relD_outside : ¬Families relD := by
  rintro (h|h|⟨a,p,q,m,n,e⟩|⟨a,b,p,q,ne,h,_,e⟩)
  · exact relD_not_extreme h
  · have le := h [true] ⟨by decide,by decide,by decide⟩
    exact (by decide : ¬relD.length ≤ 1) le
  · have c := show relD.count a = 4 by cases a <;> decide
    rw [e,List.count_append,List.count_eq_zero_of_not_mem m,List.count_cons_self,
      List.count_eq_zero_of_not_mem n] at c
    omega
  · have c := show relD.count a = 4 by cases a <;> decide
    have u := show relD.count b = 4 by cases b <;> decide
    rw [e,List.count_append,equal_count ne h] at c
    rw [e,List.count_append] at u
    simp [List.count_cons,ne,ne.symm] at c u
    omega

theorem remaining_live :
    Unresolved relD [] ∧ ¬NoOverlap.Applicable relD [] ∧ ¬NewSpecial relD [] := by
  have h := old_domain (x:=relD) (by decide) (by decide)
    ⟨by decide,by decide,by decide⟩ (φ:=fun i => if i then 1 else -1)
    (by decide) (i:=true) (by decide)
  refine ⟨h.1,h.2,?_⟩
  rintro ⟨w,(_|k),_,⟨e,_⟩|⟨e,_⟩,c⟩
  · simp [pw] at e
    exact relD_outside (e.symm ▸ c)
  · exact relD_primitive.1 e
  · exact relD_primitive.2 ⟨w,k,e⟩
  · exact relD_primitive.1 e
end Integral.BaseTests
