import VISharperBase

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def sl0 : List Idx := [0]
theorem sharpRow0 : ∀ j : Idx, (0 : Idx).val ≤ j.val → rawSpec 0 j :=
  sparseProof 0 sl0 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl1 : List Idx := [1]
theorem sharpRow1 : ∀ j : Idx, (1 : Idx).val ≤ j.val → rawSpec 1 j :=
  sparseProof 1 sl1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl2 : List Idx := [1, 2]
theorem sharpRow2 : ∀ j : Idx, (2 : Idx).val ≤ j.val → rawSpec 2 j :=
  sparseProof 2 sl2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl3 : List Idx := [3]
theorem sharpRow3 : ∀ j : Idx, (3 : Idx).val ≤ j.val → rawSpec 3 j :=
  sparseProof 3 sl3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl4 : List Idx := [1, 2, 4]
theorem sharpRow4 : ∀ j : Idx, (4 : Idx).val ≤ j.val → rawSpec 4 j :=
  sparseProof 4 sl4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl5 : List Idx := [3, 5]
theorem sharpRow5 : ∀ j : Idx, (5 : Idx).val ≤ j.val → rawSpec 5 j :=
  sparseProof 5 sl5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl6 : List Idx := [3, 5, 6]
theorem sharpRow6 : ∀ j : Idx, (6 : Idx).val ≤ j.val → rawSpec 6 j :=
  sparseProof 6 sl6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl7 : List Idx := [7]
theorem sharpRow7 : ∀ j : Idx, (7 : Idx).val ≤ j.val → rawSpec 7 j :=
  sparseProof 7 sl7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl8 : List Idx := [1, 2, 4, 8]
theorem sharpRow8 : ∀ j : Idx, (8 : Idx).val ≤ j.val → rawSpec 8 j :=
  sparseProof 8 sl8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl9 : List Idx := [3, 5, 6, 9]
theorem sharpRow9 : ∀ j : Idx, (9 : Idx).val ≤ j.val → rawSpec 9 j :=
  sparseProof 9 sl9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl10 : List Idx := [3, 5, 6, 9, 10]
theorem sharpRow10 : ∀ j : Idx, (10 : Idx).val ≤ j.val → rawSpec 10 j :=
  sparseProof 10 sl10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl11 : List Idx := [7, 11]
theorem sharpRow11 : ∀ j : Idx, (11 : Idx).val ≤ j.val → rawSpec 11 j :=
  sparseProof 11 sl11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl12 : List Idx := [3, 5, 6, 9, 10, 12]
theorem sharpRow12 : ∀ j : Idx, (12 : Idx).val ≤ j.val → rawSpec 12 j :=
  sparseProof 12 sl12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl13 : List Idx := [7, 11, 13]
theorem sharpRow13 : ∀ j : Idx, (13 : Idx).val ≤ j.val → rawSpec 13 j :=
  sparseProof 13 sl13 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl14 : List Idx := [7, 11, 13, 14]
theorem sharpRow14 : ∀ j : Idx, (14 : Idx).val ≤ j.val → rawSpec 14 j :=
  sparseProof 14 sl14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl15 : List Idx := [15]
theorem sharpRow15 : ∀ j : Idx, (15 : Idx).val ≤ j.val → rawSpec 15 j :=
  sparseProof 15 sl15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl16 : List Idx := [1, 2, 4, 8, 16]
theorem sharpRow16 : ∀ j : Idx, (16 : Idx).val ≤ j.val → rawSpec 16 j :=
  sparseProof 16 sl16 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl17 : List Idx := [3, 5, 6, 9, 10, 12, 17]
theorem sharpRow17 : ∀ j : Idx, (17 : Idx).val ≤ j.val → rawSpec 17 j :=
  sparseProof 17 sl17 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl18 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18]
theorem sharpRow18 : ∀ j : Idx, (18 : Idx).val ≤ j.val → rawSpec 18 j :=
  sparseProof 18 sl18 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl19 : List Idx := [7, 11, 13, 14, 19]
theorem sharpRow19 : ∀ j : Idx, (19 : Idx).val ≤ j.val → rawSpec 19 j :=
  sparseProof 19 sl19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl20 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20]
theorem sharpRow20 : ∀ j : Idx, (20 : Idx).val ≤ j.val → rawSpec 20 j :=
  sparseProof 20 sl20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl21 : List Idx := [7, 11, 13, 14, 19, 21]
theorem sharpRow21 : ∀ j : Idx, (21 : Idx).val ≤ j.val → rawSpec 21 j :=
  sparseProof 21 sl21 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl22 : List Idx := [7, 11, 13, 14, 19, 21, 22]
theorem sharpRow22 : ∀ j : Idx, (22 : Idx).val ≤ j.val → rawSpec 22 j :=
  sparseProof 22 sl22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl23 : List Idx := [15, 23]
theorem sharpRow23 : ∀ j : Idx, (23 : Idx).val ≤ j.val → rawSpec 23 j :=
  sparseProof 23 sl23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl24 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24]
theorem sharpRow24 : ∀ j : Idx, (24 : Idx).val ≤ j.val → rawSpec 24 j :=
  sparseProof 24 sl24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl25 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25]
theorem sharpRow25 : ∀ j : Idx, (25 : Idx).val ≤ j.val → rawSpec 25 j :=
  sparseProof 25 sl25 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl26 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26]
theorem sharpRow26 : ∀ j : Idx, (26 : Idx).val ≤ j.val → rawSpec 26 j :=
  sparseProof 26 sl26 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl27 : List Idx := [15, 23, 27]
theorem sharpRow27 : ∀ j : Idx, (27 : Idx).val ≤ j.val → rawSpec 27 j :=
  sparseProof 27 sl27 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl28 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28]
theorem sharpRow28 : ∀ j : Idx, (28 : Idx).val ≤ j.val → rawSpec 28 j :=
  sparseProof 28 sl28 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl29 : List Idx := [15, 23, 27, 29]
theorem sharpRow29 : ∀ j : Idx, (29 : Idx).val ≤ j.val → rawSpec 29 j :=
  sparseProof 29 sl29 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl30 : List Idx := [15, 23, 27, 29, 30]
theorem sharpRow30 : ∀ j : Idx, (30 : Idx).val ≤ j.val → rawSpec 30 j :=
  sparseProof 30 sl30 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl31 : List Idx := [31]
theorem sharpRow31 : ∀ j : Idx, (31 : Idx).val ≤ j.val → rawSpec 31 j :=
  sparseProof 31 sl31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Kinetic.Uniform.Grid.Fast.VI
