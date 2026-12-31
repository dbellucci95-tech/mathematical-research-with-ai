import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (args.toArray.map fun s => {module := s.toName}) {} 0
  let mut closure : CollectAxioms.State := {}
  let mut count := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if !args.any (fun s => s.toName.isPrefixOf m) then continue
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom: {ci.name}"
      if !ci.isTheorem then continue
      closure := (((CollectAxioms.collect ci.name).run env).run closure).2
      count := count + 1
  if count == 0 then throw <| IO.userError "empty inventory"
  for a in closure.axioms do
    unless [``propext,``Classical.choice,``Quot.sound].contains a do
      throw <| IO.userError s!"unapproved axiom {a}"
  let mut size := 0
  for c in closure.visited do
    let some ci := env.toKernelEnv.find? c | throw <| IO.userError s!"unknown dependency {c}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe/partial dependency {c}"
    size := size + 1
  IO.println s!"Checked {count} theorems, {size} dependencies including roots, axioms {closure.axioms}"
