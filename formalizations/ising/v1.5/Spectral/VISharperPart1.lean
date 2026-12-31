import VISharperBase

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def sl32 : List Idx := [1, 2, 4, 8, 16, 32]
theorem sharpRow32 : ∀ j : Idx, (32 : Idx).val ≤ j.val → rawSpec 32 j :=
  sparseProof 32 sl32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl33 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33]
theorem sharpRow33 : ∀ j : Idx, (33 : Idx).val ≤ j.val → rawSpec 33 j :=
  sparseProof 33 sl33 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl34 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34]
theorem sharpRow34 : ∀ j : Idx, (34 : Idx).val ≤ j.val → rawSpec 34 j :=
  sparseProof 34 sl34 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl35 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35]
theorem sharpRow35 : ∀ j : Idx, (35 : Idx).val ≤ j.val → rawSpec 35 j :=
  sparseProof 35 sl35 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl36 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36]
theorem sharpRow36 : ∀ j : Idx, (36 : Idx).val ≤ j.val → rawSpec 36 j :=
  sparseProof 36 sl36 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl37 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37]
theorem sharpRow37 : ∀ j : Idx, (37 : Idx).val ≤ j.val → rawSpec 37 j :=
  sparseProof 37 sl37 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl38 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38]
theorem sharpRow38 : ∀ j : Idx, (38 : Idx).val ≤ j.val → rawSpec 38 j :=
  sparseProof 38 sl38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl39 : List Idx := [15, 23, 27, 29, 30, 39]
theorem sharpRow39 : ∀ j : Idx, (39 : Idx).val ≤ j.val → rawSpec 39 j :=
  sparseProof 39 sl39 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl40 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40]
theorem sharpRow40 : ∀ j : Idx, (40 : Idx).val ≤ j.val → rawSpec 40 j :=
  sparseProof 40 sl40 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl41 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41]
theorem sharpRow41 : ∀ j : Idx, (41 : Idx).val ≤ j.val → rawSpec 41 j :=
  sparseProof 41 sl41 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl42 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42]
theorem sharpRow42 : ∀ j : Idx, (42 : Idx).val ≤ j.val → rawSpec 42 j :=
  sparseProof 42 sl42 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl43 : List Idx := [15, 23, 27, 29, 30, 39, 43]
theorem sharpRow43 : ∀ j : Idx, (43 : Idx).val ≤ j.val → rawSpec 43 j :=
  sparseProof 43 sl43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl44 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44]
theorem sharpRow44 : ∀ j : Idx, (44 : Idx).val ≤ j.val → rawSpec 44 j :=
  sparseProof 44 sl44 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl45 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45]
theorem sharpRow45 : ∀ j : Idx, (45 : Idx).val ≤ j.val → rawSpec 45 j :=
  sparseProof 45 sl45 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl46 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46]
theorem sharpRow46 : ∀ j : Idx, (46 : Idx).val ≤ j.val → rawSpec 46 j :=
  sparseProof 46 sl46 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl47 : List Idx := [31, 47]
theorem sharpRow47 : ∀ j : Idx, (47 : Idx).val ≤ j.val → rawSpec 47 j :=
  sparseProof 47 sl47 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl48 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
theorem sharpRow48 : ∀ j : Idx, (48 : Idx).val ≤ j.val → rawSpec 48 j :=
  sparseProof 48 sl48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl49 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49]
theorem sharpRow49 : ∀ j : Idx, (49 : Idx).val ≤ j.val → rawSpec 49 j :=
  sparseProof 49 sl49 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl50 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50]
theorem sharpRow50 : ∀ j : Idx, (50 : Idx).val ≤ j.val → rawSpec 50 j :=
  sparseProof 50 sl50 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl51 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51]
theorem sharpRow51 : ∀ j : Idx, (51 : Idx).val ≤ j.val → rawSpec 51 j :=
  sparseProof 51 sl51 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl52 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52]
theorem sharpRow52 : ∀ j : Idx, (52 : Idx).val ≤ j.val → rawSpec 52 j :=
  sparseProof 52 sl52 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl53 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53]
theorem sharpRow53 : ∀ j : Idx, (53 : Idx).val ≤ j.val → rawSpec 53 j :=
  sparseProof 53 sl53 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl54 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54]
theorem sharpRow54 : ∀ j : Idx, (54 : Idx).val ≤ j.val → rawSpec 54 j :=
  sparseProof 54 sl54 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl55 : List Idx := [31, 47, 55]
theorem sharpRow55 : ∀ j : Idx, (55 : Idx).val ≤ j.val → rawSpec 55 j :=
  sparseProof 55 sl55 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl56 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56]
theorem sharpRow56 : ∀ j : Idx, (56 : Idx).val ≤ j.val → rawSpec 56 j :=
  sparseProof 56 sl56 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl57 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57]
theorem sharpRow57 : ∀ j : Idx, (57 : Idx).val ≤ j.val → rawSpec 57 j :=
  sparseProof 57 sl57 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl58 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58]
theorem sharpRow58 : ∀ j : Idx, (58 : Idx).val ≤ j.val → rawSpec 58 j :=
  sparseProof 58 sl58 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl59 : List Idx := [31, 47, 55, 59]
theorem sharpRow59 : ∀ j : Idx, (59 : Idx).val ≤ j.val → rawSpec 59 j :=
  sparseProof 59 sl59 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl60 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]
theorem sharpRow60 : ∀ j : Idx, (60 : Idx).val ≤ j.val → rawSpec 60 j :=
  sparseProof 60 sl60 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl61 : List Idx := [31, 47, 55, 59, 61]
theorem sharpRow61 : ∀ j : Idx, (61 : Idx).val ≤ j.val → rawSpec 61 j :=
  sparseProof 61 sl61 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl62 : List Idx := [31, 47, 55, 59, 61, 62]
theorem sharpRow62 : ∀ j : Idx, (62 : Idx).val ≤ j.val → rawSpec 62 j :=
  sparseProof 62 sl62 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sl63 : List Idx := [63]
theorem sharpRow63 : ∀ j : Idx, (63 : Idx).val ≤ j.val → rawSpec 63 j :=
  sparseProof 63 sl63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Kinetic.Uniform.Grid.Fast.VI
