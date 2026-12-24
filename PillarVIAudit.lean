import Lean

open Lean

private def jsonEscape (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\""

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `PillarVI }] {}
  let allowed : List Name := [`propext, `Quot.sound]
  let thms := env.constants.fold (init := ([] : List Name)) fun acc n ci =>
    match ci with
    | .thmInfo _ =>
      if n.toString.startsWith "PillarVI.pillar_vi_" && !n.isInternal then n :: acc else acc
    | _ => acc
  let sorted := thms.mergeSort (fun a b => a.toString < b.toString)
  let ctx : Core.Context := { fileName := "PillarVIAudit", fileMap := default }
  let mut bad := 0
  let mut nNone := 0
  let mut nProp := 0
  let mut nBoth := 0
  let mut entries : List String := []
  for n in sorted do
    let axsRes ← (Lean.collectAxioms n : Core.CoreM (Array Name)).run ctx { env := env } |>.toIO'
    let axsArr ← match axsRes with
      | .ok (a, _) => pure a
      | .error _ => throw (IO.userError s!"collectAxioms failed on {n}")
    let axs := axsArr.toList.mergeSort (fun a b => a.toString < b.toString)
    let extra := axs.filter (fun a => !allowed.contains a)
    let kOk := extra.isEmpty
    if !kOk then
      IO.eprintln s!"FAIL {n}: disallowed axioms {extra}"
      bad := bad + 1
    else if axs.isEmpty then
      nNone := nNone + 1
    else if axs == [`propext] then
      nProp := nProp + 1
    else
      nBoth := nBoth + 1
    let axJson := String.intercalate ", " (axs.map (fun a => "\"" ++ jsonEscape a.toString ++ "\""))
    entries := entries ++ [s!"    \{\"name\": \"{jsonEscape n.toString}\", \"axioms\": [{axJson}], \"kernel_only\": {kOk}}"]
  IO.FS.createDirAll "generated"
  let body :=
    "{\n" ++
    "  \"archive\": \"PILLAR-VI-CISLUNAR-SWARM-Lean_Formalization\",\n" ++
    "  \"edition\": \"v12.13-Quad-Ratified\",\n" ++
    "  \"toolchain\": \"leanprover/lean4:v4.36.0\",\n" ++
    "  \"preprint_doi\": \"10.5281/zenodo.25538598\",\n" ++
    "  \"preprint_status\": \"LIVE\",\n" ++
    "  \"software_doi\": \"10.5281/zenodo.25599114\",\n" ++
    "  \"lean_doi\": null,\n" ++
    s!"  \"theorem_count\": {sorted.length},\n" ++
    s!"  \"axioms_none\": {nNone},\n" ++
    s!"  \"axioms_propext\": {nProp},\n" ++
    s!"  \"axioms_propext_quot\": {nBoth},\n" ++
    s!"  \"disallowed\": {bad},\n" ++
    "  \"theorems\": [\n" ++ String.intercalate ",\n" entries ++ "\n  ]\n}\n"
  IO.FS.writeFile "generated/pillar-vi-manifest.json" body
  IO.println s!"PillarVI KERNEL_ONLY audit (official collectAxioms): {sorted.length} theorems (none={nNone}, propext={nProp}, propext+Quot.sound={nBoth}, bad={bad})"
  if sorted.isEmpty || bad > 0 then
    IO.Process.exit 1
