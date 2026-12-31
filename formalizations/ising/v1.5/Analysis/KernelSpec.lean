import Model
namespace Conormal
variable {T A I : Type} [Ring T] [AddCommGroup A]
/-- Two-sided ideal, its generator coordinates in a free left module,
and pointwise finite support. No bound on the number of generators. -/
structure Data (T I : Type) [Ring T] where
  w : T → Prop
  p : T → Prop
  zero : w 0
  add : ∀ {x y}, w x → w y → w (x+y)
  left : ∀ a {x}, w x → w (a*x)
  right : ∀ {x}, w x → ∀ a, w (x*a)
  e : I → T
  mem : ∀ i, w (e i)
  d : I → T → T
  dz : ∀ i, d i 0 = 0
  da : ∀ i {x y}, w x → w y → d i (x+y) = d i x + d i y
  dl : ∀ i a {x}, w x → d i (a*x) = a * d i x
  basis : ∀ y, w y → ∃ S : Finset I, ∀ U : Finset I, S ⊆ U → (∑ i ∈ U, d i y * e i) = y
variable (D : Data T I)
/-- Only the restriction to W × W is used. Values elsewhere are immaterial. -/
structure Balanced (f : T → T → A) : Prop where
  z : ∀ x, D.w x → f x 0 = 0
  z' : ∀ y, D.w y → f 0 y = 0
  add : ∀ x y z, D.w x → D.w y → D.w z → f x (y+z) = f x y + f x z
  add' : ∀ x y z, D.w x → D.w y → D.w z → f (x+y) z = f x z + f y z
  bal : ∀ x r y, D.w x → D.w y → f x (r*y) = f (x*r) y
  kill : ∀ x p y, D.w x → D.p p → D.w y → f (x*p) y = 0
def Pairs (l : List (T × T)) := ∀ v ∈ l, D.w v.1 ∧ D.w v.2
def Triple (l : List (T × T × T)) := ∀ v ∈ l, D.w v.1 ∧ D.p v.2.1 ∧ D.w v.2.2
def split (v : T × T × T) := (v.1*v.2.1,v.2.2)
def mult (l : List (T × T)) := (l.map (fun v => v.1*v.2)).sum
def observe (f : T → T → A) (l : List (T × T)) := (l.map (fun v => f v.1 v.2)).sum
def Kernel := ∀ (T A I : Type) [Ring T] [AddCommGroup A] (D : Data T I) (f : T → T → A),
  Balanced D f → ∀ l m, Pairs D l → Triple D m → mult l = mult (m.map split) → observe f l = 0
end Conormal
