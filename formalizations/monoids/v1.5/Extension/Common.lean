import MonoidVI

noncomputable section
open scoped Classical
namespace Mono.Power.Lift
universe u
variable {A H : Type u} [LinearOrder H] {F : H → List A → H} {w : List A}

structure Action (w : List A) (F : H → List A → H) : Prop where
  right : ∀ {g h : H}, g < h → ∀ t : List A, F g t < F h t
  nil : ∀ g, F g [] = g
  mul : ∀ g l t, F g (l++t) = F (F g l) t
  root : ∀ g, F g w = g

def chain (F : H → List A → H) (g : H) : List A → (H × A) → ℚ
  | [] => 0
  | a::l => (fun e => if e = (g,a) then 1 else 0) + chain F (F g [a]) l

def relations (F : H → List A → H) (w : List A) :=
  Submodule.span ℚ (Set.range (fun g => chain F g w))

theorem chain_append (d : Action w F) (g : H) (p q : List A) :
    chain F g (p ++ q) = chain F g p + chain F (F g p) q := by
  induction p generalizing g with
  | nil => simp only [List.nil_append,chain,zero_add,d.nil]
  | cons a l ih =>
    have h : F g (a::l) = F (F g [a]) l := d.mul _ [a] _
    simp only [List.cons_append,chain,ih,h,add_assoc]

end Mono.Power.Lift
