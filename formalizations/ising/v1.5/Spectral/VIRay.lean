import VIGram

namespace Kinetic.Uniform.Grid.Fast.VI
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def ray (i : Idx) : ℤ := (if Nat.blt i.val 32 then (if Nat.blt i.val 16 then (if Nat.blt i.val 8 then (if Nat.blt i.val 4 then (if Nat.blt i.val 2 then (if Nat.blt i.val 1 then 0 else 0) else (if Nat.blt i.val 3 then 0 else 0)) else (if Nat.blt i.val 6 then (if Nat.blt i.val 5 then 0 else 0) else (if Nat.blt i.val 7 then 0 else -4064))) else (if Nat.blt i.val 12 then (if Nat.blt i.val 10 then (if Nat.blt i.val 9 then 0 else 0) else (if Nat.blt i.val 11 then 0 else 412473)) else (if Nat.blt i.val 14 then (if Nat.blt i.val 13 then 0 else -132254) else (if Nat.blt i.val 15 then 84757 else 0)))) else (if Nat.blt i.val 24 then (if Nat.blt i.val 20 then (if Nat.blt i.val 18 then (if Nat.blt i.val 17 then 0 else 0) else (if Nat.blt i.val 19 then 0 else -416051)) else (if Nat.blt i.val 22 then (if Nat.blt i.val 21 then 0 else 49169) else (if Nat.blt i.val 23 then 260728 else 0))) else (if Nat.blt i.val 28 then (if Nat.blt i.val 26 then (if Nat.blt i.val 25 then 0 else 166836) else (if Nat.blt i.val 27 then -182605 else 0)) else (if Nat.blt i.val 30 then (if Nat.blt i.val 29 then -22365 else 0) else (if Nat.blt i.val 31 then 0 else 0))))) else (if Nat.blt i.val 48 then (if Nat.blt i.val 40 then (if Nat.blt i.val 36 then (if Nat.blt i.val 34 then (if Nat.blt i.val 33 then 0 else 0) else (if Nat.blt i.val 35 then 0 else 22365)) else (if Nat.blt i.val 38 then (if Nat.blt i.val 37 then 0 else 182605) else (if Nat.blt i.val 39 then -166836 else 0))) else (if Nat.blt i.val 44 then (if Nat.blt i.val 42 then (if Nat.blt i.val 41 then 0 else -260728) else (if Nat.blt i.val 43 then -49169 else 0)) else (if Nat.blt i.val 46 then (if Nat.blt i.val 45 then 416051 else 0) else (if Nat.blt i.val 47 then 0 else 0)))) else (if Nat.blt i.val 56 then (if Nat.blt i.val 52 then (if Nat.blt i.val 50 then (if Nat.blt i.val 49 then 0 else -84757) else (if Nat.blt i.val 51 then 132254 else 0)) else (if Nat.blt i.val 54 then (if Nat.blt i.val 53 then -412473 else 0) else (if Nat.blt i.val 55 then 0 else 0))) else (if Nat.blt i.val 60 then (if Nat.blt i.val 58 then (if Nat.blt i.val 57 then 4064 else 0) else (if Nat.blt i.val 59 then 0 else 0)) else (if Nat.blt i.val 62 then (if Nat.blt i.val 61 then 0 else 0) else (if Nat.blt i.val 63 then 0 else 0))))))

def ztotal (f : Idx → ℤ) := zup (fun i => f ⟨i%64, Nat.mod_lt _ (by decide)⟩) 64

theorem ztotal_eq (f : Idx → ℤ) : ztotal f = ∑ i, f i := by
  rw [ztotal, ←zup_eq, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Nat.mod_eq_of_lt k.isLt,Fin.eta]

theorem ray_int :
    (∑ k, (∑ i, fac i k * ray i)^2) < 7*10^44 * (∑ i, (ray i)^2) := by
  simp only [← ztotal_eq]
  decide +kernel

end Kinetic.Uniform.Grid.Fast.VI
