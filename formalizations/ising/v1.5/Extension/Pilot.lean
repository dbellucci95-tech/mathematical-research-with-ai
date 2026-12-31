import SampleCached
namespace Kinetic.Uniform.Grid.Fast
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def baseARow : List ℕ := [99868141528093179986814152, 21976411984470002197641, 21976411984470002197641, 0, 21976411984470002197641, 0, 0, 0, 21976411984470002197641, 0, 0, 0, 0, 0, 0, 0, 21976411984470002197641, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21976411984470002197641, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem baseAZero : ∀ i : Fin 64, (qBase false .A).read 0 i = baseARow[i.val]! := by
  simp only [qBase,saveT_eq]
  decide +kernel
#print axioms baseAZero

def baseBRow : List ℕ := [99626400996264009962640099, 263716943813640026371694, 21976411984470002197641, 0, 21976411984470002197641, 0, 0, 0, 21976411984470002197641, 0, 0, 0, 0, 0, 0, 0, 21976411984470002197641, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21976411984470002197641, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem baseBZero : ∀ i : Fin 64, (qBase false .B).read 0 i = baseBRow[i.val]! := by
  simp only [qBase,saveT_eq]
  decide +kernel
#print axioms baseBZero

def baseCRow : List ℕ := [99626400996264009962640099, 21976411984470002197641, 263716943813640026371694, 0, 21976411984470002197641, 0, 0, 0, 21976411984470002197641, 0, 0, 0, 0, 0, 0, 0, 21976411984470002197641, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21976411984470002197641, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem baseCZero : ∀ i : Fin 64, (qBase false .C).read 0 i = baseCRow[i.val]! := by
  simp only [qBase,saveT_eq]
  decide +kernel
#print axioms baseCZero

def revisedARow : List ℕ := [99973680747466771943676799, 4386542088871342720533, 4386542088871342720533, 0, 4386542088871342720533, 0, 0, 0, 4386542088871342720533, 0, 0, 0, 0, 0, 0, 0, 4386542088871342720533, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4386542088871342720533, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem revisedAZero : ∀ i : Fin 64, (qBase true .A).read 0 i = revisedARow[i.val]! := by
  simp only [qBase,saveT_eq]
  decide +kernel
#print axioms revisedAZero

def revisedBRow : List ℕ := [99925428784489187173750932, 52638505066456112646400, 4386542088871342720533, 0, 4386542088871342720533, 0, 0, 0, 4386542088871342720533, 0, 0, 0, 0, 0, 0, 0, 4386542088871342720533, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4386542088871342720533, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem revisedBZero : ∀ i : Fin 64, (qBase true .B).read 0 i = revisedBRow[i.val]! := by
  simp only [qBase,saveT_eq]
  decide +kernel
#print axioms revisedBZero

def revisedCRow : List ℕ := [99925428784489187173750932, 4386542088871342720533, 52638505066456112646400, 0, 4386542088871342720533, 0, 0, 0, 4386542088871342720533, 0, 0, 0, 0, 0, 0, 0, 4386542088871342720533, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4386542088871342720533, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem revisedCZero : ∀ i : Fin 64, (qBase true .C).read 0 i = revisedCRow[i.val]! := by
  simp only [qBase,saveT_eq]
  decide +kernel
#print axioms revisedCZero

end Kinetic.Uniform.Grid.Fast
