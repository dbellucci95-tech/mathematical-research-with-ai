import VICeilingBase

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def tl0 : List Idx := [0]
theorem ceilingRow0 : ∀ j : Idx, (0 : Idx).val ≤ j.val → upperSpec 0 j :=
  upperProof 0 tl0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl1 : List Idx := [1]
theorem ceilingRow1 : ∀ j : Idx, (1 : Idx).val ≤ j.val → upperSpec 1 j :=
  upperProof 1 tl1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl2 : List Idx := [1, 2]
theorem ceilingRow2 : ∀ j : Idx, (2 : Idx).val ≤ j.val → upperSpec 2 j :=
  upperProof 2 tl2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl3 : List Idx := [3]
theorem ceilingRow3 : ∀ j : Idx, (3 : Idx).val ≤ j.val → upperSpec 3 j :=
  upperProof 3 tl3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl4 : List Idx := [1, 2, 4]
theorem ceilingRow4 : ∀ j : Idx, (4 : Idx).val ≤ j.val → upperSpec 4 j :=
  upperProof 4 tl4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl5 : List Idx := [3, 5]
theorem ceilingRow5 : ∀ j : Idx, (5 : Idx).val ≤ j.val → upperSpec 5 j :=
  upperProof 5 tl5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl6 : List Idx := [3, 5, 6]
theorem ceilingRow6 : ∀ j : Idx, (6 : Idx).val ≤ j.val → upperSpec 6 j :=
  upperProof 6 tl6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl7 : List Idx := [7]
theorem ceilingRow7 : ∀ j : Idx, (7 : Idx).val ≤ j.val → upperSpec 7 j :=
  upperProof 7 tl7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl8 : List Idx := [1, 2, 4, 8]
theorem ceilingRow8 : ∀ j : Idx, (8 : Idx).val ≤ j.val → upperSpec 8 j :=
  upperProof 8 tl8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl9 : List Idx := [3, 5, 6, 9]
theorem ceilingRow9 : ∀ j : Idx, (9 : Idx).val ≤ j.val → upperSpec 9 j :=
  upperProof 9 tl9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl10 : List Idx := [3, 5, 6, 9, 10]
theorem ceilingRow10 : ∀ j : Idx, (10 : Idx).val ≤ j.val → upperSpec 10 j :=
  upperProof 10 tl10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl11 : List Idx := [7, 11]
theorem ceilingRow11 : ∀ j : Idx, (11 : Idx).val ≤ j.val → upperSpec 11 j :=
  upperProof 11 tl11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl12 : List Idx := [3, 5, 6, 9, 10, 12]
theorem ceilingRow12 : ∀ j : Idx, (12 : Idx).val ≤ j.val → upperSpec 12 j :=
  upperProof 12 tl12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl13 : List Idx := [7, 11, 13]
theorem ceilingRow13 : ∀ j : Idx, (13 : Idx).val ≤ j.val → upperSpec 13 j :=
  upperProof 13 tl13 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl14 : List Idx := [7, 11, 13, 14]
theorem ceilingRow14 : ∀ j : Idx, (14 : Idx).val ≤ j.val → upperSpec 14 j :=
  upperProof 14 tl14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl15 : List Idx := [15]
theorem ceilingRow15 : ∀ j : Idx, (15 : Idx).val ≤ j.val → upperSpec 15 j :=
  upperProof 15 tl15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl16 : List Idx := [1, 2, 4, 8, 16]
theorem ceilingRow16 : ∀ j : Idx, (16 : Idx).val ≤ j.val → upperSpec 16 j :=
  upperProof 16 tl16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl17 : List Idx := [3, 5, 6, 9, 10, 12, 17]
theorem ceilingRow17 : ∀ j : Idx, (17 : Idx).val ≤ j.val → upperSpec 17 j :=
  upperProof 17 tl17 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl18 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18]
theorem ceilingRow18 : ∀ j : Idx, (18 : Idx).val ≤ j.val → upperSpec 18 j :=
  upperProof 18 tl18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl19 : List Idx := [7, 11, 13, 14, 19]
theorem ceilingRow19 : ∀ j : Idx, (19 : Idx).val ≤ j.val → upperSpec 19 j :=
  upperProof 19 tl19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl20 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20]
theorem ceilingRow20 : ∀ j : Idx, (20 : Idx).val ≤ j.val → upperSpec 20 j :=
  upperProof 20 tl20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl21 : List Idx := [7, 11, 13, 14, 19, 21]
theorem ceilingRow21 : ∀ j : Idx, (21 : Idx).val ≤ j.val → upperSpec 21 j :=
  upperProof 21 tl21 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl22 : List Idx := [7, 11, 13, 14, 19, 21, 22]
theorem ceilingRow22 : ∀ j : Idx, (22 : Idx).val ≤ j.val → upperSpec 22 j :=
  upperProof 22 tl22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl23 : List Idx := [15, 23]
theorem ceilingRow23 : ∀ j : Idx, (23 : Idx).val ≤ j.val → upperSpec 23 j :=
  upperProof 23 tl23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl24 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24]
theorem ceilingRow24 : ∀ j : Idx, (24 : Idx).val ≤ j.val → upperSpec 24 j :=
  upperProof 24 tl24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl25 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25]
theorem ceilingRow25 : ∀ j : Idx, (25 : Idx).val ≤ j.val → upperSpec 25 j :=
  upperProof 25 tl25 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl26 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26]
theorem ceilingRow26 : ∀ j : Idx, (26 : Idx).val ≤ j.val → upperSpec 26 j :=
  upperProof 26 tl26 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl27 : List Idx := [15, 23, 27]
theorem ceilingRow27 : ∀ j : Idx, (27 : Idx).val ≤ j.val → upperSpec 27 j :=
  upperProof 27 tl27 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl28 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28]
theorem ceilingRow28 : ∀ j : Idx, (28 : Idx).val ≤ j.val → upperSpec 28 j :=
  upperProof 28 tl28 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl29 : List Idx := [15, 23, 27, 29]
theorem ceilingRow29 : ∀ j : Idx, (29 : Idx).val ≤ j.val → upperSpec 29 j :=
  upperProof 29 tl29 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl30 : List Idx := [15, 23, 27, 29, 30]
theorem ceilingRow30 : ∀ j : Idx, (30 : Idx).val ≤ j.val → upperSpec 30 j :=
  upperProof 30 tl30 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl31 : List Idx := [31]
theorem ceilingRow31 : ∀ j : Idx, (31 : Idx).val ≤ j.val → upperSpec 31 j :=
  upperProof 31 tl31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Kinetic.Uniform.Grid.Fast.VI
