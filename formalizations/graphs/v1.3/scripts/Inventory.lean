import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (args.toArray.map fun s => {module := s.toName}) {} 0
  let mut count := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if !args.any (fun s => s.toName.isPrefixOf m) then continue
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom: {ci.name}"
      if !ci.isTheorem then continue
      let action : CoreM (Array Name) := collectAxioms ci.name
      let (axs, _) ← action.toIO {fileName := "", fileMap := default} {env}
      let names := axs.toList.map toString
      unless names.all (fun s => ["Classical.choice","propext","Quot.sound"].contains s) do
        throw <| IO.userError s!"unapproved {ci.name}: {names}"
      IO.println s!"{m}\t{ci.name}\t{String.intercalate "," names}\t{hash ci.type}"
      count := count + 1
  if count == 0 then throw <| IO.userError "empty inventory"
