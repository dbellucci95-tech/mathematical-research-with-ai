import VILaws
namespace Kinetic.Uniform.Grid.Fast.VI
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev F := Nat → Nat → Nat → Nat
def skip (f : F) (z x y : Nat) := if Nat.beq y 0 then z else f z x y
def mac (z x y : Nat) := Nat.add z (Nat.mul x y)
theorem skip_eq (z x y : Nat) : skip mac z x y = mac z x y := by
   cases y <;> rfl

def evalFull (f : F) (x y : Row) := (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f (skip f 0 x.n0 y.n0) x.n1 y.n1) x.n2 y.n2) x.n3 y.n3) x.n4 y.n4) x.n5 y.n5) x.n6 y.n6) x.n7 y.n7) x.n8 y.n8) x.n9 y.n9) x.n10 y.n10) x.n11 y.n11) x.n12 y.n12) x.n13 y.n13) x.n14 y.n14) x.n15 y.n15) x.n16 y.n16) x.n17 y.n17) x.n18 y.n18) x.n19 y.n19) x.n20 y.n20) x.n21 y.n21) x.n22 y.n22) x.n23 y.n23) x.n24 y.n24) x.n25 y.n25) x.n26 y.n26) x.n27 y.n27) x.n28 y.n28) x.n29 y.n29) x.n30 y.n30) x.n31 y.n31) x.n32 y.n32) x.n33 y.n33) x.n34 y.n34) x.n35 y.n35) x.n36 y.n36) x.n37 y.n37) x.n38 y.n38) x.n39 y.n39) x.n40 y.n40) x.n41 y.n41) x.n42 y.n42) x.n43 y.n43) x.n44 y.n44) x.n45 y.n45) x.n46 y.n46) x.n47 y.n47) x.n48 y.n48) x.n49 y.n49) x.n50 y.n50) x.n51 y.n51) x.n52 y.n52) x.n53 y.n53) x.n54 y.n54) x.n55 y.n55) x.n56 y.n56) x.n57 y.n57) x.n58 y.n58) x.n59 y.n59) x.n60 y.n60) x.n61 y.n61) x.n62 y.n62) x.n63 y.n63)
theorem eval_eq (x y : Row) : evalFull mac x y / D = dot x y := by
  simp only [evalFull,skip_eq]
  rfl

def stencil (f : F) (q : Idx → Row) (x : Row) := tab fun i => evalFull f x (q i)
theorem stencil_step (q : Idx → Row) (x : Row) :
    finish (stencil mac q x) = step q x := by
  rw [←tab_rd (finish _), ←tab_rd (step _ _)]
  apply congrArg tab
  funext j
  rw [rd_div,stencil,rd_tab,eval_eq,step,rd_tab]
end Kinetic.Uniform.Grid.Fast.VI
