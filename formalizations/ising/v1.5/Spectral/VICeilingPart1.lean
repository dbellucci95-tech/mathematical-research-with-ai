import VICeilingBase

namespace Kinetic.Uniform.Grid.Fast.VI
open Sample
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def tl32 : List Idx := [1, 2, 4, 8, 16, 32]
theorem ceilingRow32 : ∀ j : Idx, (32 : Idx).val ≤ j.val → upperSpec 32 j :=
  upperProof 32 tl32 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl33 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33]
theorem ceilingRow33 : ∀ j : Idx, (33 : Idx).val ≤ j.val → upperSpec 33 j :=
  upperProof 33 tl33 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl34 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34]
theorem ceilingRow34 : ∀ j : Idx, (34 : Idx).val ≤ j.val → upperSpec 34 j :=
  upperProof 34 tl34 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl35 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35]
theorem ceilingRow35 : ∀ j : Idx, (35 : Idx).val ≤ j.val → upperSpec 35 j :=
  upperProof 35 tl35 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl36 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36]
theorem ceilingRow36 : ∀ j : Idx, (36 : Idx).val ≤ j.val → upperSpec 36 j :=
  upperProof 36 tl36 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl37 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37]
theorem ceilingRow37 : ∀ j : Idx, (37 : Idx).val ≤ j.val → upperSpec 37 j :=
  upperProof 37 tl37 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl38 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38]
theorem ceilingRow38 : ∀ j : Idx, (38 : Idx).val ≤ j.val → upperSpec 38 j :=
  upperProof 38 tl38 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl39 : List Idx := [15, 23, 27, 29, 30, 39]
theorem ceilingRow39 : ∀ j : Idx, (39 : Idx).val ≤ j.val → upperSpec 39 j :=
  upperProof 39 tl39 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl40 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40]
theorem ceilingRow40 : ∀ j : Idx, (40 : Idx).val ≤ j.val → upperSpec 40 j :=
  upperProof 40 tl40 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl41 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41]
theorem ceilingRow41 : ∀ j : Idx, (41 : Idx).val ≤ j.val → upperSpec 41 j :=
  upperProof 41 tl41 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl42 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42]
theorem ceilingRow42 : ∀ j : Idx, (42 : Idx).val ≤ j.val → upperSpec 42 j :=
  upperProof 42 tl42 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl43 : List Idx := [15, 23, 27, 29, 30, 39, 43]
theorem ceilingRow43 : ∀ j : Idx, (43 : Idx).val ≤ j.val → upperSpec 43 j :=
  upperProof 43 tl43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl44 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44]
theorem ceilingRow44 : ∀ j : Idx, (44 : Idx).val ≤ j.val → upperSpec 44 j :=
  upperProof 44 tl44 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl45 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45]
theorem ceilingRow45 : ∀ j : Idx, (45 : Idx).val ≤ j.val → upperSpec 45 j :=
  upperProof 45 tl45 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl46 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46]
theorem ceilingRow46 : ∀ j : Idx, (46 : Idx).val ≤ j.val → upperSpec 46 j :=
  upperProof 46 tl46 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl47 : List Idx := [31, 47]
theorem ceilingRow47 : ∀ j : Idx, (47 : Idx).val ≤ j.val → upperSpec 47 j :=
  upperProof 47 tl47 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl48 : List Idx := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
theorem ceilingRow48 : ∀ j : Idx, (48 : Idx).val ≤ j.val → upperSpec 48 j :=
  upperProof 48 tl48 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl49 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49]
theorem ceilingRow49 : ∀ j : Idx, (49 : Idx).val ≤ j.val → upperSpec 49 j :=
  upperProof 49 tl49 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl50 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50]
theorem ceilingRow50 : ∀ j : Idx, (50 : Idx).val ≤ j.val → upperSpec 50 j :=
  upperProof 50 tl50 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl51 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51]
theorem ceilingRow51 : ∀ j : Idx, (51 : Idx).val ≤ j.val → upperSpec 51 j :=
  upperProof 51 tl51 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl52 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52]
theorem ceilingRow52 : ∀ j : Idx, (52 : Idx).val ≤ j.val → upperSpec 52 j :=
  upperProof 52 tl52 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl53 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53]
theorem ceilingRow53 : ∀ j : Idx, (53 : Idx).val ≤ j.val → upperSpec 53 j :=
  upperProof 53 tl53 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl54 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54]
theorem ceilingRow54 : ∀ j : Idx, (54 : Idx).val ≤ j.val → upperSpec 54 j :=
  upperProof 54 tl54 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl55 : List Idx := [31, 47, 55]
theorem ceilingRow55 : ∀ j : Idx, (55 : Idx).val ≤ j.val → upperSpec 55 j :=
  upperProof 55 tl55 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl56 : List Idx := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56]
theorem ceilingRow56 : ∀ j : Idx, (56 : Idx).val ≤ j.val → upperSpec 56 j :=
  upperProof 56 tl56 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl57 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57]
theorem ceilingRow57 : ∀ j : Idx, (57 : Idx).val ≤ j.val → upperSpec 57 j :=
  upperProof 57 tl57 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl58 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58]
theorem ceilingRow58 : ∀ j : Idx, (58 : Idx).val ≤ j.val → upperSpec 58 j :=
  upperProof 58 tl58 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl59 : List Idx := [31, 47, 55, 59]
theorem ceilingRow59 : ∀ j : Idx, (59 : Idx).val ≤ j.val → upperSpec 59 j :=
  upperProof 59 tl59 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl60 : List Idx := [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60]
theorem ceilingRow60 : ∀ j : Idx, (60 : Idx).val ≤ j.val → upperSpec 60 j :=
  upperProof 60 tl60 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl61 : List Idx := [31, 47, 55, 59, 61]
theorem ceilingRow61 : ∀ j : Idx, (61 : Idx).val ≤ j.val → upperSpec 61 j :=
  upperProof 61 tl61 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl62 : List Idx := [31, 47, 55, 59, 61, 62]
theorem ceilingRow62 : ∀ j : Idx, (62 : Idx).val ≤ j.val → upperSpec 62 j :=
  upperProof 62 tl62 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tl63 : List Idx := [63]
theorem ceilingRow63 : ∀ j : Idx, (63 : Idx).val ≤ j.val → upperSpec 63 j :=
  upperProof 63 tl63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Kinetic.Uniform.Grid.Fast.VI
