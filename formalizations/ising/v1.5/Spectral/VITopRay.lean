import VIRay

namespace Kinetic.Uniform.Grid.Fast.VI
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def topRay (i : Idx) : ℤ := (if Nat.blt i.val 32 then (if Nat.blt i.val 16 then (if Nat.blt i.val 8 then (if Nat.blt i.val 4 then (if Nat.blt i.val 2 then (if Nat.blt i.val 1 then 0 else 0) else (if Nat.blt i.val 3 then 0 else 0)) else (if Nat.blt i.val 6 then (if Nat.blt i.val 5 then 0 else 0) else (if Nat.blt i.val 7 then 0 else 243320))) else (if Nat.blt i.val 12 then (if Nat.blt i.val 10 then (if Nat.blt i.val 9 then 0 else 0) else (if Nat.blt i.val 11 then 0 else 210357)) else (if Nat.blt i.val 14 then (if Nat.blt i.val 13 then 0 else 222974) else (if Nat.blt i.val 15 then 243759 else 0)))) else (if Nat.blt i.val 24 then (if Nat.blt i.val 20 then (if Nat.blt i.val 18 then (if Nat.blt i.val 17 then 0 else 0) else (if Nat.blt i.val 19 then 0 else 209597)) else (if Nat.blt i.val 22 then (if Nat.blt i.val 21 then 0 else 204522) else (if Nat.blt i.val 23 then 217464 else 0))) else (if Nat.blt i.val 28 then (if Nat.blt i.val 26 then (if Nat.blt i.val 25 then 0 else 218400) else (if Nat.blt i.val 27 then 217000 else 0)) else (if Nat.blt i.val 30 then (if Nat.blt i.val 29 then 244072 else 0) else (if Nat.blt i.val 31 then 0 else 0))))) else (if Nat.blt i.val 48 then (if Nat.blt i.val 40 then (if Nat.blt i.val 36 then (if Nat.blt i.val 34 then (if Nat.blt i.val 33 then 0 else 0) else (if Nat.blt i.val 35 then 0 else 244072)) else (if Nat.blt i.val 38 then (if Nat.blt i.val 37 then 0 else 217000) else (if Nat.blt i.val 39 then 218400 else 0))) else (if Nat.blt i.val 44 then (if Nat.blt i.val 42 then (if Nat.blt i.val 41 then 0 else 217464) else (if Nat.blt i.val 43 then 204522 else 0)) else (if Nat.blt i.val 46 then (if Nat.blt i.val 45 then 209597 else 0) else (if Nat.blt i.val 47 then 0 else 0)))) else (if Nat.blt i.val 56 then (if Nat.blt i.val 52 then (if Nat.blt i.val 50 then (if Nat.blt i.val 49 then 0 else 243759) else (if Nat.blt i.val 51 then 222974 else 0)) else (if Nat.blt i.val 54 then (if Nat.blt i.val 53 then 210357 else 0) else (if Nat.blt i.val 55 then 0 else 0))) else (if Nat.blt i.val 60 then (if Nat.blt i.val 58 then (if Nat.blt i.val 57 then 243320 else 0) else (if Nat.blt i.val 59 then 0 else 0)) else (if Nat.blt i.val 62 then (if Nat.blt i.val 61 then 0 else 0) else (if Nat.blt i.val 63 then 0 else 0))))))

theorem top_int :
    31665895 * 10^47 * (∑ i, (topRay i)^2) < (∑ k, (∑ i, fac i k * topRay i)^2) := by
  simp only [← ztotal_eq]
  decide +kernel

end Kinetic.Uniform.Grid.Fast.VI
