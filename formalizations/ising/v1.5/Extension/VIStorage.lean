import SampleRun
import IsingWeights
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false

structure Row where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
  n6 : Nat
  n7 : Nat
  n8 : Nat
  n9 : Nat
  n10 : Nat
  n11 : Nat
  n12 : Nat
  n13 : Nat
  n14 : Nat
  n15 : Nat
  n16 : Nat
  n17 : Nat
  n18 : Nat
  n19 : Nat
  n20 : Nat
  n21 : Nat
  n22 : Nat
  n23 : Nat
  n24 : Nat
  n25 : Nat
  n26 : Nat
  n27 : Nat
  n28 : Nat
  n29 : Nat
  n30 : Nat
  n31 : Nat
  n32 : Nat
  n33 : Nat
  n34 : Nat
  n35 : Nat
  n36 : Nat
  n37 : Nat
  n38 : Nat
  n39 : Nat
  n40 : Nat
  n41 : Nat
  n42 : Nat
  n43 : Nat
  n44 : Nat
  n45 : Nat
  n46 : Nat
  n47 : Nat
  n48 : Nat
  n49 : Nat
  n50 : Nat
  n51 : Nat
  n52 : Nat
  n53 : Nat
  n54 : Nat
  n55 : Nat
  n56 : Nat
  n57 : Nat
  n58 : Nat
  n59 : Nat
  n60 : Nat
  n61 : Nat
  n62 : Nat
  n63 : Nat
def rd (x : Row) (i : Idx) : Nat := (if Nat.blt i.val 32 then (if Nat.blt i.val 16 then (if Nat.blt i.val 8 then (if Nat.blt i.val 4 then (if Nat.blt i.val 2 then (if Nat.blt i.val 1 then x.n0 else x.n1) else (if Nat.blt i.val 3 then x.n2 else x.n3)) else (if Nat.blt i.val 6 then (if Nat.blt i.val 5 then x.n4 else x.n5) else (if Nat.blt i.val 7 then x.n6 else x.n7))) else (if Nat.blt i.val 12 then (if Nat.blt i.val 10 then (if Nat.blt i.val 9 then x.n8 else x.n9) else (if Nat.blt i.val 11 then x.n10 else x.n11)) else (if Nat.blt i.val 14 then (if Nat.blt i.val 13 then x.n12 else x.n13) else (if Nat.blt i.val 15 then x.n14 else x.n15)))) else (if Nat.blt i.val 24 then (if Nat.blt i.val 20 then (if Nat.blt i.val 18 then (if Nat.blt i.val 17 then x.n16 else x.n17) else (if Nat.blt i.val 19 then x.n18 else x.n19)) else (if Nat.blt i.val 22 then (if Nat.blt i.val 21 then x.n20 else x.n21) else (if Nat.blt i.val 23 then x.n22 else x.n23))) else (if Nat.blt i.val 28 then (if Nat.blt i.val 26 then (if Nat.blt i.val 25 then x.n24 else x.n25) else (if Nat.blt i.val 27 then x.n26 else x.n27)) else (if Nat.blt i.val 30 then (if Nat.blt i.val 29 then x.n28 else x.n29) else (if Nat.blt i.val 31 then x.n30 else x.n31))))) else (if Nat.blt i.val 48 then (if Nat.blt i.val 40 then (if Nat.blt i.val 36 then (if Nat.blt i.val 34 then (if Nat.blt i.val 33 then x.n32 else x.n33) else (if Nat.blt i.val 35 then x.n34 else x.n35)) else (if Nat.blt i.val 38 then (if Nat.blt i.val 37 then x.n36 else x.n37) else (if Nat.blt i.val 39 then x.n38 else x.n39))) else (if Nat.blt i.val 44 then (if Nat.blt i.val 42 then (if Nat.blt i.val 41 then x.n40 else x.n41) else (if Nat.blt i.val 43 then x.n42 else x.n43)) else (if Nat.blt i.val 46 then (if Nat.blt i.val 45 then x.n44 else x.n45) else (if Nat.blt i.val 47 then x.n46 else x.n47)))) else (if Nat.blt i.val 56 then (if Nat.blt i.val 52 then (if Nat.blt i.val 50 then (if Nat.blt i.val 49 then x.n48 else x.n49) else (if Nat.blt i.val 51 then x.n50 else x.n51)) else (if Nat.blt i.val 54 then (if Nat.blt i.val 53 then x.n52 else x.n53) else (if Nat.blt i.val 55 then x.n54 else x.n55))) else (if Nat.blt i.val 60 then (if Nat.blt i.val 58 then (if Nat.blt i.val 57 then x.n56 else x.n57) else (if Nat.blt i.val 59 then x.n58 else x.n59)) else (if Nat.blt i.val 62 then (if Nat.blt i.val 61 then x.n60 else x.n61) else (if Nat.blt i.val 63 then x.n62 else x.n63))))))
def tab (f : Idx → Nat) : Row := ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12,f 13,f 14,f 15,f 16,f 17,f 18,f 19,f 20,f 21,f 22,f 23,f 24,f 25,f 26,f 27,f 28,f 29,f 30,f 31,f 32,f 33,f 34,f 35,f 36,f 37,f 38,f 39,f 40,f 41,f 42,f 43,f 44,f 45,f 46,f 47,f 48,f 49,f 50,f 51,f 52,f 53,f 54,f 55,f 56,f 57,f 58,f 59,f 60,f 61,f 62,f 63⟩
def ok (x y : Row) := Nat.beq x.n0 y.n0 && Nat.beq x.n1 y.n1 && Nat.beq x.n2 y.n2 && Nat.beq x.n3 y.n3 && Nat.beq x.n4 y.n4 && Nat.beq x.n5 y.n5 && Nat.beq x.n6 y.n6 && Nat.beq x.n7 y.n7 && Nat.beq x.n8 y.n8 && Nat.beq x.n9 y.n9 && Nat.beq x.n10 y.n10 && Nat.beq x.n11 y.n11 && Nat.beq x.n12 y.n12 && Nat.beq x.n13 y.n13 && Nat.beq x.n14 y.n14 && Nat.beq x.n15 y.n15 && Nat.beq x.n16 y.n16 && Nat.beq x.n17 y.n17 && Nat.beq x.n18 y.n18 && Nat.beq x.n19 y.n19 && Nat.beq x.n20 y.n20 && Nat.beq x.n21 y.n21 && Nat.beq x.n22 y.n22 && Nat.beq x.n23 y.n23 && Nat.beq x.n24 y.n24 && Nat.beq x.n25 y.n25 && Nat.beq x.n26 y.n26 && Nat.beq x.n27 y.n27 && Nat.beq x.n28 y.n28 && Nat.beq x.n29 y.n29 && Nat.beq x.n30 y.n30 && Nat.beq x.n31 y.n31 && Nat.beq x.n32 y.n32 && Nat.beq x.n33 y.n33 && Nat.beq x.n34 y.n34 && Nat.beq x.n35 y.n35 && Nat.beq x.n36 y.n36 && Nat.beq x.n37 y.n37 && Nat.beq x.n38 y.n38 && Nat.beq x.n39 y.n39 && Nat.beq x.n40 y.n40 && Nat.beq x.n41 y.n41 && Nat.beq x.n42 y.n42 && Nat.beq x.n43 y.n43 && Nat.beq x.n44 y.n44 && Nat.beq x.n45 y.n45 && Nat.beq x.n46 y.n46 && Nat.beq x.n47 y.n47 && Nat.beq x.n48 y.n48 && Nat.beq x.n49 y.n49 && Nat.beq x.n50 y.n50 && Nat.beq x.n51 y.n51 && Nat.beq x.n52 y.n52 && Nat.beq x.n53 y.n53 && Nat.beq x.n54 y.n54 && Nat.beq x.n55 y.n55 && Nat.beq x.n56 y.n56 && Nat.beq x.n57 y.n57 && Nat.beq x.n58 y.n58 && Nat.beq x.n59 y.n59 && Nat.beq x.n60 y.n60 && Nat.beq x.n61 y.n61 && Nat.beq x.n62 y.n62 && Nat.beq x.n63 y.n63
def aadd (c : Nat) (x v : Row) : Row := ⟨Nat.add v.n0 (Nat.mul c x.n0),Nat.add v.n1 (Nat.mul c x.n1),Nat.add v.n2 (Nat.mul c x.n2),Nat.add v.n3 (Nat.mul c x.n3),Nat.add v.n4 (Nat.mul c x.n4),Nat.add v.n5 (Nat.mul c x.n5),Nat.add v.n6 (Nat.mul c x.n6),Nat.add v.n7 (Nat.mul c x.n7),Nat.add v.n8 (Nat.mul c x.n8),Nat.add v.n9 (Nat.mul c x.n9),Nat.add v.n10 (Nat.mul c x.n10),Nat.add v.n11 (Nat.mul c x.n11),Nat.add v.n12 (Nat.mul c x.n12),Nat.add v.n13 (Nat.mul c x.n13),Nat.add v.n14 (Nat.mul c x.n14),Nat.add v.n15 (Nat.mul c x.n15),Nat.add v.n16 (Nat.mul c x.n16),Nat.add v.n17 (Nat.mul c x.n17),Nat.add v.n18 (Nat.mul c x.n18),Nat.add v.n19 (Nat.mul c x.n19),Nat.add v.n20 (Nat.mul c x.n20),Nat.add v.n21 (Nat.mul c x.n21),Nat.add v.n22 (Nat.mul c x.n22),Nat.add v.n23 (Nat.mul c x.n23),Nat.add v.n24 (Nat.mul c x.n24),Nat.add v.n25 (Nat.mul c x.n25),Nat.add v.n26 (Nat.mul c x.n26),Nat.add v.n27 (Nat.mul c x.n27),Nat.add v.n28 (Nat.mul c x.n28),Nat.add v.n29 (Nat.mul c x.n29),Nat.add v.n30 (Nat.mul c x.n30),Nat.add v.n31 (Nat.mul c x.n31),Nat.add v.n32 (Nat.mul c x.n32),Nat.add v.n33 (Nat.mul c x.n33),Nat.add v.n34 (Nat.mul c x.n34),Nat.add v.n35 (Nat.mul c x.n35),Nat.add v.n36 (Nat.mul c x.n36),Nat.add v.n37 (Nat.mul c x.n37),Nat.add v.n38 (Nat.mul c x.n38),Nat.add v.n39 (Nat.mul c x.n39),Nat.add v.n40 (Nat.mul c x.n40),Nat.add v.n41 (Nat.mul c x.n41),Nat.add v.n42 (Nat.mul c x.n42),Nat.add v.n43 (Nat.mul c x.n43),Nat.add v.n44 (Nat.mul c x.n44),Nat.add v.n45 (Nat.mul c x.n45),Nat.add v.n46 (Nat.mul c x.n46),Nat.add v.n47 (Nat.mul c x.n47),Nat.add v.n48 (Nat.mul c x.n48),Nat.add v.n49 (Nat.mul c x.n49),Nat.add v.n50 (Nat.mul c x.n50),Nat.add v.n51 (Nat.mul c x.n51),Nat.add v.n52 (Nat.mul c x.n52),Nat.add v.n53 (Nat.mul c x.n53),Nat.add v.n54 (Nat.mul c x.n54),Nat.add v.n55 (Nat.mul c x.n55),Nat.add v.n56 (Nat.mul c x.n56),Nat.add v.n57 (Nat.mul c x.n57),Nat.add v.n58 (Nat.mul c x.n58),Nat.add v.n59 (Nat.mul c x.n59),Nat.add v.n60 (Nat.mul c x.n60),Nat.add v.n61 (Nat.mul c x.n61),Nat.add v.n62 (Nat.mul c x.n62),Nat.add v.n63 (Nat.mul c x.n63)⟩
def finish (x : Row) : Row := ⟨Nat.div x.n0 100000000000000000000000000,Nat.div x.n1 100000000000000000000000000,Nat.div x.n2 100000000000000000000000000,Nat.div x.n3 100000000000000000000000000,Nat.div x.n4 100000000000000000000000000,Nat.div x.n5 100000000000000000000000000,Nat.div x.n6 100000000000000000000000000,Nat.div x.n7 100000000000000000000000000,Nat.div x.n8 100000000000000000000000000,Nat.div x.n9 100000000000000000000000000,Nat.div x.n10 100000000000000000000000000,Nat.div x.n11 100000000000000000000000000,Nat.div x.n12 100000000000000000000000000,Nat.div x.n13 100000000000000000000000000,Nat.div x.n14 100000000000000000000000000,Nat.div x.n15 100000000000000000000000000,Nat.div x.n16 100000000000000000000000000,Nat.div x.n17 100000000000000000000000000,Nat.div x.n18 100000000000000000000000000,Nat.div x.n19 100000000000000000000000000,Nat.div x.n20 100000000000000000000000000,Nat.div x.n21 100000000000000000000000000,Nat.div x.n22 100000000000000000000000000,Nat.div x.n23 100000000000000000000000000,Nat.div x.n24 100000000000000000000000000,Nat.div x.n25 100000000000000000000000000,Nat.div x.n26 100000000000000000000000000,Nat.div x.n27 100000000000000000000000000,Nat.div x.n28 100000000000000000000000000,Nat.div x.n29 100000000000000000000000000,Nat.div x.n30 100000000000000000000000000,Nat.div x.n31 100000000000000000000000000,Nat.div x.n32 100000000000000000000000000,Nat.div x.n33 100000000000000000000000000,Nat.div x.n34 100000000000000000000000000,Nat.div x.n35 100000000000000000000000000,Nat.div x.n36 100000000000000000000000000,Nat.div x.n37 100000000000000000000000000,Nat.div x.n38 100000000000000000000000000,Nat.div x.n39 100000000000000000000000000,Nat.div x.n40 100000000000000000000000000,Nat.div x.n41 100000000000000000000000000,Nat.div x.n42 100000000000000000000000000,Nat.div x.n43 100000000000000000000000000,Nat.div x.n44 100000000000000000000000000,Nat.div x.n45 100000000000000000000000000,Nat.div x.n46 100000000000000000000000000,Nat.div x.n47 100000000000000000000000000,Nat.div x.n48 100000000000000000000000000,Nat.div x.n49 100000000000000000000000000,Nat.div x.n50 100000000000000000000000000,Nat.div x.n51 100000000000000000000000000,Nat.div x.n52 100000000000000000000000000,Nat.div x.n53 100000000000000000000000000,Nat.div x.n54 100000000000000000000000000,Nat.div x.n55 100000000000000000000000000,Nat.div x.n56 100000000000000000000000000,Nat.div x.n57 100000000000000000000000000,Nat.div x.n58 100000000000000000000000000,Nat.div x.n59 100000000000000000000000000,Nat.div x.n60 100000000000000000000000000,Nat.div x.n61 100000000000000000000000000,Nat.div x.n62 100000000000000000000000000,Nat.div x.n63 100000000000000000000000000⟩
def zero : Row := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def start (i : Idx) := tab (fun j => if i = j then D else 0)
def dot (x y : Row) : Nat := Nat.div (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (Nat.mul x.n0 y.n0)) (Nat.mul x.n1 y.n1)) (Nat.mul x.n2 y.n2)) (Nat.mul x.n3 y.n3)) (Nat.mul x.n4 y.n4)) (Nat.mul x.n5 y.n5)) (Nat.mul x.n6 y.n6)) (Nat.mul x.n7 y.n7)) (Nat.mul x.n8 y.n8)) (Nat.mul x.n9 y.n9)) (Nat.mul x.n10 y.n10)) (Nat.mul x.n11 y.n11)) (Nat.mul x.n12 y.n12)) (Nat.mul x.n13 y.n13)) (Nat.mul x.n14 y.n14)) (Nat.mul x.n15 y.n15)) (Nat.mul x.n16 y.n16)) (Nat.mul x.n17 y.n17)) (Nat.mul x.n18 y.n18)) (Nat.mul x.n19 y.n19)) (Nat.mul x.n20 y.n20)) (Nat.mul x.n21 y.n21)) (Nat.mul x.n22 y.n22)) (Nat.mul x.n23 y.n23)) (Nat.mul x.n24 y.n24)) (Nat.mul x.n25 y.n25)) (Nat.mul x.n26 y.n26)) (Nat.mul x.n27 y.n27)) (Nat.mul x.n28 y.n28)) (Nat.mul x.n29 y.n29)) (Nat.mul x.n30 y.n30)) (Nat.mul x.n31 y.n31)) (Nat.mul x.n32 y.n32)) (Nat.mul x.n33 y.n33)) (Nat.mul x.n34 y.n34)) (Nat.mul x.n35 y.n35)) (Nat.mul x.n36 y.n36)) (Nat.mul x.n37 y.n37)) (Nat.mul x.n38 y.n38)) (Nat.mul x.n39 y.n39)) (Nat.mul x.n40 y.n40)) (Nat.mul x.n41 y.n41)) (Nat.mul x.n42 y.n42)) (Nat.mul x.n43 y.n43)) (Nat.mul x.n44 y.n44)) (Nat.mul x.n45 y.n45)) (Nat.mul x.n46 y.n46)) (Nat.mul x.n47 y.n47)) (Nat.mul x.n48 y.n48)) (Nat.mul x.n49 y.n49)) (Nat.mul x.n50 y.n50)) (Nat.mul x.n51 y.n51)) (Nat.mul x.n52 y.n52)) (Nat.mul x.n53 y.n53)) (Nat.mul x.n54 y.n54)) (Nat.mul x.n55 y.n55)) (Nat.mul x.n56 y.n56)) (Nat.mul x.n57 y.n57)) (Nat.mul x.n58 y.n58)) (Nat.mul x.n59 y.n59)) (Nat.mul x.n60 y.n60)) (Nat.mul x.n61 y.n61)) (Nat.mul x.n62 y.n62)) (Nat.mul x.n63 y.n63)) 100000000000000000000000000
def step (q : Idx → Row) (x : Row) : Row := tab fun i => dot x (q i)
def runRow (advance : Row → Row) (x : Row) : Row :=
  let p0 := x
  let a0 := zero
  let a1 := aadd 7808166600115315231064125 p0 a0
  let p1 := advance p0
  let a2 := aadd 19910824830294053839213521 p1 a1
  let p2 := advance p1
  let a3 := aadd 25386301658624918644997239 p2 a2
  let p3 := advance p2
  let a4 := aadd 21578356409831180848247653 p3 a3
  let p4 := advance p3
  let a5 := aadd 13756202211267377790757879 p4 a4
  let p5 := advance p4
  let a6 := aadd 7015663127746362673286518 p5 a5
  let p6 := advance p5
  let a7 := aadd 2981656829292204136146770 p6 a6
  let p7 := advance p6
  let a8 := aadd 1086174987813588649596323 p7 a7
  let p8 := advance p7
  let a9 := aadd 346218277365581382058828 p8 a8
  let p9 := advance p8
  let a10 := aadd 98095178586914724916667 p9 a9
  let p10 := advance p9
  let a11 := aadd 25014270539663254853750 p10 a10
  let p11 := advance p10
  let a12 := aadd 5798762716012845443369 p11 a11
  let p12 := advance p11
  let a13 := aadd 1232237077152729656715 p12 a12
  let p13 := advance p12
  let a14 := aadd 241708042056881586509 p13 a13
  let p14 := advance p13
  let a15 := aadd 44025393374646288971 p14 a14
  let p15 := advance p14
  let a16 := aadd 7484316873689869125 p15 a15
  let p16 := advance p15
  let a17 := aadd 1192813001744322891 p16 a16
  let p17 := advance p16
  let a18 := aadd 178921950261648433 p17 a17
  let p18 := advance p17
  let a19 := aadd 25347276287066861 p18 a18
  let p19 := advance p18
  let a20 := aadd 3401871291158973 p19 a19
  let p20 := advance p19
  let a21 := aadd 433738589622769 p20 a20
  let p21 := advance p20
  let a22 := aadd 52668257311336 p21 a21
  let p22 := advance p21
  let a23 := aadd 6104729824723 p22 a22
  let p23 := advance p22
  let a24 := aadd 676828741436 p23 a23
  let p24 := advance p23
  let a25 := aadd 71913053777 p24 a24
  let p25 := advance p24
  let a26 := aadd 7335131485 p25 a25
  let p26 := advance p25
  let a27 := aadd 719407126 p26 a26
  let p27 := advance p26
  let a28 := aadd 67944006 p27 a27
  let p28 := advance p27
  let a29 := aadd 6187757 p28 a28
  let p29 := advance p28
  let a30 := aadd 544095 p29 a29
  let p30 := advance p29
  let a31 := aadd 46248 p30 a30
  let p31 := advance p30
  let a32 := aadd 3804 p31 a31
  let p32 := advance p31
  let a33 := aadd 303 p32 a32
  finish a33
end Kinetic.Uniform.Grid.Fast.VI
