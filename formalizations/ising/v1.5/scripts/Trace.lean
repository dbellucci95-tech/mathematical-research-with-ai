import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (args.toArray.map fun s => {module := s.toName}) {} 0
  let mut closure : CollectAxioms.State := {}
  let mut roots : Array (Name × Name × UInt64) := #[]
  let mut count := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if !args.any (fun s => s.toName.isPrefixOf m) then continue
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom: {ci.name}"
      if !ci.isTheorem then continue
      closure := (((CollectAxioms.collect ci.name).run env).run closure).2
      roots := roots.push (m,ci.name,hash ci.type)
      count := count + 1
  if count == 0 then throw <| IO.userError "empty inventory"
  for a in closure.axioms do
    unless [``propext,``Classical.choice,``Quot.sound].contains a do
      throw <| IO.userError s!"unapproved axiom {a}"
  let mut parents : Std.HashMap Name (Array Name) := {}
  for c in closure.visited do
    let some ci := env.toKernelEnv.find? c | throw <| IO.userError s!"unknown dependency {c}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe/partial dependency {c}"
    for d in ci.getUsedConstantsAsSet do
      parents := parents.insert d ((parents.getD d #[]).push c)
  let mut ax : Std.HashMap Name (Array String) := {}
  for a in closure.axioms do
    let mut batch := #[a]
    let mut seen : NameSet := {}
    while !batch.isEmpty do
      let c := batch.back!
      batch := batch.pop
      if seen.contains c then continue
      seen := seen.insert c
      ax := ax.insert c ((ax.getD c #[]).push a.toString)
      batch := batch ++ (parents.getD c #[])
  for (m,c,t) in roots do
    let names := (ax.getD c #[]).toList
    IO.println s!"{m}\t{c}\t{String.intercalate "," names}\t{t}"
