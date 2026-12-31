import VIEntries
namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem check79 (P : Fin 79 → Prop)
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9)
    (h10 : P 10)
    (h11 : P 11)
    (h12 : P 12)
    (h13 : P 13)
    (h14 : P 14)
    (h15 : P 15)
    (h16 : P 16)
    (h17 : P 17)
    (h18 : P 18)
    (h19 : P 19)
    (h20 : P 20)
    (h21 : P 21)
    (h22 : P 22)
    (h23 : P 23)
    (h24 : P 24)
    (h25 : P 25)
    (h26 : P 26)
    (h27 : P 27)
    (h28 : P 28)
    (h29 : P 29)
    (h30 : P 30)
    (h31 : P 31)
    (h32 : P 32)
    (h33 : P 33)
    (h34 : P 34)
    (h35 : P 35)
    (h36 : P 36)
    (h37 : P 37)
    (h38 : P 38)
    (h39 : P 39)
    (h40 : P 40)
    (h41 : P 41)
    (h42 : P 42)
    (h43 : P 43)
    (h44 : P 44)
    (h45 : P 45)
    (h46 : P 46)
    (h47 : P 47)
    (h48 : P 48)
    (h49 : P 49)
    (h50 : P 50)
    (h51 : P 51)
    (h52 : P 52)
    (h53 : P 53)
    (h54 : P 54)
    (h55 : P 55)
    (h56 : P 56)
    (h57 : P 57)
    (h58 : P 58)
    (h59 : P 59)
    (h60 : P 60)
    (h61 : P 61)
    (h62 : P 62)
    (h63 : P 63)
    (h64 : P 64)
    (h65 : P 65)
    (h66 : P 66)
    (h67 : P 67)
    (h68 : P 68)
    (h69 : P 69)
    (h70 : P 70)
    (h71 : P 71)
    (h72 : P 72)
    (h73 : P 73)
    (h74 : P 74)
    (h75 : P 75)
    (h76 : P 76)
    (h77 : P 77)
    (h78 : P 78)
    : ∀ i, P i := by
  refine Fin.forall_fin_succ.mpr ⟨h0,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h1,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h2,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h3,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h4,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h5,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h6,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h7,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h8,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h9,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h10,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h11,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h12,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h13,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h14,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h15,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h16,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h17,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h18,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h19,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h20,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h21,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h22,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h23,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h24,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h25,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h26,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h27,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h28,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h29,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h30,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h31,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h32,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h33,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h34,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h35,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h36,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h37,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h38,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h39,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h40,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h41,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h42,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h43,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h44,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h45,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h46,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h47,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h48,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h49,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h50,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h51,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h52,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h53,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h54,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h55,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h56,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h57,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h58,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h59,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h60,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h61,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h62,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h63,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h64,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h65,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h66,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h67,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h68,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h69,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h70,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h71,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h72,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h73,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h74,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h75,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h76,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h77,?_⟩
  exact Fin.forall_fin_one.mpr h78
theorem check7 (P : Fin 7 → Prop)
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    : ∀ i, P i := by
  refine Fin.forall_fin_succ.mpr ⟨h0,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h1,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h2,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h3,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h4,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h5,?_⟩
  exact Fin.forall_fin_one.mpr h6
end Kinetic.Uniform.Grid.Fast.VI
