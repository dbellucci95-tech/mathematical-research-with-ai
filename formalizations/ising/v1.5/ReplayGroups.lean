import Lean
open Lean
/- Replay disjoint groups using a shared immutable import environment.
Each group is in topological order. No sibling group can supply a declaration. -/
def batch (initial : Environment) (targets : List String) : IO Nat := do
  let mut base := initial
  let mut seen := base.header.moduleNames
  let mut count := 0
  for x in targets do
    let m := x.toName
    if seen.contains m then throw <| IO.userError s!"already present: {m}"
    let path ← findOLean m
    let (md, _) ← readModuleData path
    for i in md.imports do
      unless i.runtimeOnly || seen.contains i.module do
        throw <| IO.userError s!"missing dependency {i.module} of {m}"
    seen := seen.push m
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
  return count

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (bases,groups) := args.partition (·.startsWith "+")
  if groups.isEmpty || bases.isEmpty then throw <| IO.userError "expected +base target"
  let base ← importModules (bases.toArray.map fun s => {module := (s.drop 1).toName}) {} 0
  let members := groups.map (·.splitOn ",")
  unless members.flatten.eraseDups.length == members.flatten.length do
    throw <| IO.userError "duplicate target"
  let jobs ← members.mapM fun ms => IO.asTask (batch base ms)
  let mut count := 0
  for job in jobs do
    match (← IO.wait job) with
    | .error e => throw e
    | .ok n => count := count+n
  IO.println s!"REPLAY OK {count}"
