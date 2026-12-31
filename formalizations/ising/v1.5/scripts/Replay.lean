import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (bases,targets) := args.partition (·.startsWith "+")
  if targets.isEmpty || bases.isEmpty then throw <| IO.userError "expected +base target"
  let mut base ← importModules (bases.toArray.map fun s => {module := (s.drop 1).toName}) {} 0
  let env ← importModules (targets.toArray.map fun s => {module := s.toName}) {} 0
  let baseline := base.header.moduleNames
  let mut count := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if baseline.contains m then continue
    unless targets.any (fun s => s.toName.isPrefixOf m) do
      throw <| IO.userError s!"unexpected dependency {m}"
    let mut cs : Std.HashMap Name ConstantInfo := {}
    let mut dup := 0
    let mut skip := 0
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        skip := skip+1
        continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom: {ci.name}"
      if let some prev := base.toKernelEnv.constants.find? ci.name then
        unless prev.type == ci.type && prev.levelParams == ci.levelParams &&
            prev.isTheorem && ci.isTheorem do
          throw <| IO.userError s!"duplicate: {ci.name}"
        dup := dup+1
      else
        cs := cs.insert ci.name ci
    let t ← Lean.Environment.replay cs base
    for (name,ci) in cs.toList do
      let some result := t.toKernelEnv.constants.find? name
        | throw <| IO.userError s!"missing: {name}"
      unless result.type == ci.type && result.levelParams == ci.levelParams do
        throw <| IO.userError s!"type mismatch: {name}"
    IO.println s!"{m}: replayed {cs.size}, repeated theorem types {dup}, unsafe/partial skipped {skip}"
    count := count + cs.size
    base := Lean.Environment.ofKernelEnv t.toKernelEnv
  if count == 0 then throw <| IO.userError "empty replay"
  IO.println s!"REPLAY OK {count}"
