module
import all Lean.Util.CollectAxioms
import Lean
import Lean.Replay

/-!
# Check full declaration bodies, including private proofs

Run with `lake env lean -DwarningAsError=true --run scripts/CheckProofs.lean`
after the build. Append `--fresh` to replay the local declarations and
their proof dependencies from the empty environment using Lean's kernel.
Only declarations reachable from the nine project roots are replayed.
Use `--fresh --verbose` to trace each nonempty batch on stderr.

Loading the private .olean parts gives access to all proof terms. Skip
the compiler IR, which has no role in either check and can otherwise
exhaust the OS limit on mapped files. No project code runs in this script.
-/

open Lean

private def roots : Array Name := #[`Wormholes, `Bosonization, `EuclideanSemigroup,
  `HilbertSum, `HilbertKernel, `SpectralMoments, `SuperHilbert, `UnitaryDuality, `WStar]

private def kernelFiles : IO (NameMap ImportArtifacts) := do
  let sp ← searchPathRef.get
  let mut files := {}
  for path in ← sp.findAllWithExt "olean" do
    let some m ← searchModuleNameOfFileName path sp | continue
    let file ← findOLean m
    let mut parts := #[file]
    let server := OLeanLevel.server.adjustFileName file
    if ← server.pathExists then
      parts := parts.push server
      let priv := OLeanLevel.private.adjustFileName file
      if ← priv.pathExists then parts := parts.push priv
    files := files.insert m (ImportArtifacts.ofArrays #[parts, #[]])
  return files

/-- Recompute the union of dependencies directly from bodies, without using
any precomputed lists of axioms in imported environment extensions. -/
private def dependencies (env : Environment) (names : Array Name) : CollectAxioms.State :=
  CollectAxioms.runM env do
    for n in names do
      CollectAxioms.collect (fun _ _ => none) n
    get

public def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--fresh"] || args == ["--fresh", "--verbose"] do
    throw <| IO.userError "Expected no argument or --fresh [--verbose]"
  initSearchPath (← findSysroot)
  let env ← importModules (roots.map fun module => {module}) {}
    (level := .private) (arts := ← kernelFiles)
  let mods := env.allImportedModuleNames
  let mut names := #[]
  for root in roots do
    let start := names.size
    let mut count := 0
    for i in [:mods.size] do
      if root.isPrefixOf mods[i]! then
        count := count + 1
        let data := env.header.moduleData[i]!
        names := names ++ data.constNames
        for ci in data.constants do
          if ci.isAxiom then throw <| IO.userError s!"Local axiom {ci.name}"
    if names.size == start then throw <| IO.userError s!"No declarations for {root}"
    IO.println s!"{root}  {count} modules  {names.size - start} declarations"
  let unique := names.foldl (init := ({} : NameSet)) fun s n => s.insert n
  let used := dependencies env names
  let axs := used.axioms.toArray.qsort Name.lt
  IO.println s!"{names.size} entries including private proofs, {unique.size} distinct names"
  IO.println s!"Axiom dependencies computed from the declaration bodies {axs}"
  for ax in axs do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected axiom {ax}"
  unless args.isEmpty do
    let all := env.constants.map₁
    let consts := all.filter fun n _ => used.seen.contains n
    let mut generated := #[]
    for n in unique do
      let some c := consts[n]? | throw <| IO.userError s!"Missing declaration {n}"
      if c.isUnsafe || c.isPartial then generated := generated.push n
    IO.println s!"Excluded by the Lean replay API {generated.size} names {generated}"
    IO.println s!"Replaying {consts.size} of {all.size} constants with Lean's kernel"
    (← IO.getStdout).flush
    -- Import order puts the prerequisites of each module first. Using
    -- one batch per module also bounds the size of the replay worklist.
    let mut kernel := (← mkEmptyEnvironment).toKernelEnv
    let mut seen : NameSet := {}
    for i in [:mods.size] do
      let mut batch : Std.HashMap Name ConstantInfo := {}
      let start := seen.size
      for n in env.header.moduleData[i]!.constNames do
        if let some c := consts[n]? then
          unless seen.contains n do
            batch := batch.insert n c
            seen := seen.insert n
      if !batch.isEmpty then
        if args.contains "--verbose" then
          IO.eprintln s!"{start}  {mods[i]!}  {batch.size} names"
        try
          kernel ← kernel.replay batch
        catch e =>
          throw <| IO.userError s!"While replaying {mods[i]!}\n{e}"
        if seen.size / 10000 > start / 10000 then
          IO.println s!"Processed {seen.size} names through {mods[i]!}"
          (← IO.getStdout).flush
    for (n, c) in consts do
      unless seen.contains n do throw <| IO.userError s!"No module for {n}"
      unless c.isUnsafe || c.isPartial || (kernel.find? n).isSome do
        throw <| IO.userError s!"Kernel did not receive {n}"
    IO.println "Kernel replay passed"
