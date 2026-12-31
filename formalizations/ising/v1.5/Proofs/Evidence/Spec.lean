import Std
namespace Sample
abbrev Row := List Int
abbrev Rows := List Row
def absRow (v : Row) : Nat := (v.map Int.natAbs).sum
def dot (v w : Row) : Int := (List.zipWith (· * ·) v w).sum
def D : Nat := 10^26
def F : Nat := 10^12
def ok (r i : Nat) (c : Row) (columns : Rows) : Bool :=
  let diffs := columns.zipIdx.map (fun p =>
    (if p.2 = i then Int.ofNat (D*F) else 0) - dot c p.1)
  c.length == r && decide (absRow diffs + 20000*r*absRow c < D*F)
def valid (r : Nat) (C columns : Rows) : Bool :=
  r != 0 && C.length == r && columns.length == r &&
  columns.all (fun v => v.length == r) && C.zipIdx.all (fun p => ok r p.2 p.1 columns)
end Sample
