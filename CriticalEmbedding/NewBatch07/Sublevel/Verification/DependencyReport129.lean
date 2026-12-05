import CriticalEmbedding.NewBatch07.Sublevel.AllChecksBridgeRadial
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-!
# Direct declaration dependencies of the checked packets

Run Lean from the repository root. The public declaration manifests
identify the search roots. The single JSON object on stdout records constants
occurring in each checked type and value, including constants on projection
expressions. Generated and private local constants are followed by their full
kernel names. External constants are leaves with their defining modules.

The module import graph is recorded independently. A missing declaration or
value is marked explicitly so that unavailable proof bodies are distinguishable
from inspected bodies with no constant occurrences.
-/

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let scope := `CriticalEmbedding.NewBatch07.Sublevel
  let folder := "CriticalEmbedding/NewBatch07/Sublevel/Verification/"
  let mut roots : Array Name := #[]
  let mut rootModules : Std.HashMap Name Name := {}
  for filename in #["declarations.json", "second/declarations.json",
      "third/declarations.json", "fourth/declarations.json",
      "fifth/declarations.json", "sixth/declarations.json",
      "seventh/declarations.json", "eighth/declarations.json"] do
    let manifest ← ofExcept <| Json.parse (← IO.FS.readFile (folder ++ filename))
    for record in ← ofExcept manifest.getArr? do
      let name := (← ofExcept (record.getObjValAs? String "name")).toName
      let modName := scope ++ (← ofExcept (record.getObjValAs? String "module")).toName
      if rootModules.contains name then throwError "duplicate manifest entry {name}"
      roots := roots.push name
      rootModules := rootModules.insert name modName
  let origin (name : Name) : Option Name := do
    let idx ← env.getModuleIdxFor? name
    return (← env.header.modules[idx]?).module
  let strings (names : Array Name) := (names.map (fun n => n.toString)).qsort (· < ·)
  let mut modules : Array Json := #[]
  for mod in env.header.modules, data in env.header.moduleData do
    if scope.isPrefixOf mod.module then
      modules := modules.push <| Json.mkObj [
        ("module", toJson mod.module.toString),
        ("imports", toJson (strings (data.imports.map (·.module))))]
  let mut pending := roots
  let mut seen : NameSet := {}
  let mut externalNames : NameSet := {}
  let mut unavailable : Array Name := #[]
  let mut nodes : Array Json := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let moduleName := origin name
    if let some expected := rootModules[name]? then
      if let some actual := moduleName then
        unless expected == actual do
          throwError "manifest assigns {name} to {expected}, kernel assigns it to {actual}"
    let some ci := env.find? name | do
      unavailable := unavailable.push name
      nodes := nodes.push <| Json.mkObj [
        ("name", toJson name.toString), ("bodyStatus", "missing_constant"),
        ("module", toJson (moduleName.map (·.toString))), ("typeDeps", Json.null),
        ("valueDeps", Json.null), ("publicRoot", toJson (rootModules.contains name))]
      continue
    let signature := ci.type.getUsedConstants
    let value := (ci.value? (allowOpaque := true)).map Expr.getUsedConstants
    if value.isNone then unavailable := unavailable.push name
    for dep in signature ++ value.getD #[] do
      if (origin dep).any scope.isPrefixOf then
        unless seen.contains dep do pending := pending.push dep
      else
        externalNames := externalNames.insert dep
    nodes := nodes.push <| Json.mkObj [
      ("name", toJson name.toString), ("module", toJson (moduleName.map (·.toString))),
      ("publicRoot", toJson (rootModules.contains name)),
      ("privateUserName", toJson ((privateToUserName? name).map (·.toString))),
      ("kernelKind", toJson (reprStr (ConstantKind.ofConstantInfo ci))),
      ("bodyStatus", if value.isSome then "inspected" else "no_value_in_environment"),
      ("typeDeps", toJson (strings signature)), ("valueDeps", toJson (value.map strings))]
  let leaves := (externalNames.toArray.qsort Name.quickLt).map fun name =>
    Json.mkObj [("name", toJson name.toString), ("module", toJson ((origin name).map (·.toString)))]
  let report := Json.mkObj [
    ("schema", "critical-embedding-direct-dependencies-v1"),
    ("source", "Lean.Environment; Expr.getUsedConstants"),
    ("publicRoots", toJson (strings roots)), ("moduleImports", .arr modules),
    ("localNodes", .arr nodes), ("externalLeaves", .arr leaves),
    ("unavailableValues", toJson (strings unavailable))]
  IO.println report.compress
