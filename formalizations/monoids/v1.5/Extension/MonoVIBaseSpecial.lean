import MonoVIBaseClosed
import MonoVIBaseOverlap
import MonoVIBaseExtreme

/-! Explicit residual domain after the new special families. -/
namespace Mono.Power
set_option autoImplicit false
universe u
variable {A : Type u} {x y w : List A} {k : Nat}

def Primitive (w : List A) :=
  w ≠ [] ∧ ¬∃ (r : List A) (m : Nat), w = pw r (m+2)

def Families (w : List A) :=
  Extreme w ∨ Unbordered w ∨
  (∃ (a : A) (p q : List A), a ∉ p ∧ a ∉ q ∧ w = p++a::q) ∨
  (∃ (a b : A) (p q : List A), a ≠ b ∧ Paired.Blocks a b p ∧ p = a::q ∧ w = p++[a])

theorem family_resolution (ha : Listed A) (s : Side w k x y) (nw : w ≠ []) (h : Families w) :
    FreeInfinity x y := by
  rcases h with ex|u|⟨a,p,q,hp,hq,rfl⟩|⟨a,b,p,q,ne,k,i,rfl⟩
  · exact extreme_power ha s ex
  · exact unbordered_power ha s nw u
  · exact marked_power ha s hp hq
  · exact paired_power ha s ne k i

theorem primitive_root {w : List A} (nw : w ≠ []) : ∃ r k, Primitive r ∧ w = pw r (k+1) := by
  by_cases h : ∃ (r : List A) (m : Nat), w = pw r (m+2)
  · obtain ⟨r,m,e⟩ := h
    have nr : r ≠ [] := by
      intro er
      have empty (n : Nat) : pw ([] : List A) n = [] := by
        induction n with
        | zero => rfl
        | succ _ ih => rw [pw,ih]; rfl
      exact nw (by rw [e,er,empty])
    have lt : r.length < w.length := by
      rw [e,pw,pw,List.length_append,List.length_append]
      have := List.length_pos_iff.mpr nr
      omega
    obtain ⟨u,n,j,i⟩ := primitive_root nr
    have mul := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos (m+1))
    exact ⟨u,(n+1)*(m+2)-1,j,by rw [e,i,pw_mul,Nat.sub_add_cancel mul]⟩
  exact ⟨w,0,⟨nw,h⟩,by simp [pw]⟩
termination_by w.length

theorem primitive_side (ne : x ≠ y) (h : x = [] ∨ y = []) :
    ∃ w k, Primitive w ∧ Side w k x y := by
  rcases h with rfl|rfl
  · obtain ⟨w,k,p,e⟩ := primitive_root (Ne.symm ne)
    exact ⟨w,k,p,.inr ⟨rfl,e⟩⟩
  · obtain ⟨w,k,p,e⟩ := primitive_root ne
    exact ⟨w,k,p,.inl ⟨e,rfl⟩⟩

end Mono.Power

namespace Integral
open Mono
universe u
variable {A : Type u} {x y : List A}

def NewSpecial (x y : List A) :=
  ∃ w k, w ≠ [] ∧ Power.Side w k x y ∧ Power.Families w

theorem new_special_free (ha : Listed A) (h : NewSpecial x y) : FreeInfinity x y := by
  obtain ⟨w,k,nw,s,u⟩ := h
  exact Power.family_resolution ha s nw u

theorem new_special_ordinary (ha : Listed A) (h : NewSpecial x y) : Ordinary x y :=
  ordinary_of_free (new_special_free ha h)

theorem new_special_conormal (ha : Listed A) (h : NewSpecial x y) (n : ℕ) : CFin x y n :=
  (infinite_shift x y ha).mp (new_special_ordinary ha h) n

def SpecialRemainder := ∀ {A : Type u}, Listed A → ∀ x y : List A, Unresolved x y →
  ¬NoOverlap.Applicable x y → x = [] ∨ y = [] → ¬NewSpecial x y → ∀ n : ℕ, CFin x y (n+1)

theorem special_narrow (h : SpecialRemainder.{u}) : SpecialBord.{u} := by
  intro A ha x y m k e n
  by_cases r : NewSpecial x y
  · exact new_special_conormal ha r (n+1)
  exact h ha x y m k e r n

theorem combined_narrow (s : SidesObligation.{u}) (m : MiddleObligation.{u})
    (p : SpecialRemainder.{u}) : Mono.Goal.{u} ∧ Main.{u} :=
  combined_three s m (special_narrow p)

/-- A sufficient algebraic input on the remaining primitive roots. -/
def PrimitiveKernel := ∀ {A : Type u}, Listed A → ∀ x y : List A, Unresolved x y →
  ¬NoOverlap.Applicable x y → ¬NewSpecial x y →
  ∀ w k, Power.Primitive w → Power.Side w k x y → ¬Power.Families w → Power.Kernel w k x y

theorem primitive_reduction (p : PrimitiveKernel.{u}) : SpecialRemainder.{u} := by
  intro A ha x y m k e r n
  obtain ⟨w,i,h,s⟩ := Power.primitive_side m.1.1 e
  have K := p ha x y m k r w i h s (fun j => r ⟨w,i,h.1,s,j⟩)
  have f := Power.kernel_resolution ha s h.1 K
  exact (infinite_shift x y ha).mp (ordinary_of_free f) (n+1)
end Integral
