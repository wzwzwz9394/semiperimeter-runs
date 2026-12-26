import Lean

/-! Independent traversal of the imported kernel declarations. -/
open Lean

def dependencies (c : ConstantInfo) : Array Name :=
  let direct := c.type.getUsedConstants
  match c with
  | .defnInfo f => direct ++ f.value.getUsedConstants
  | .opaqueInfo f => direct ++ f.value.getUsedConstants
  | .thmInfo f => direct ++ f.value.getUsedConstants
  | .inductInfo f => direct ++ f.ctors.toArray
  | _ => direct

def inspect (env : Environment) (start : Name) (out : IO.FS.Handle) : IO Unit := do
  let mut stack := #[start]
  let mut seen : NameSet := {}
  let mut assumptions : NameSet := {}
  let mut unsafeCount := 0
  let mut edgeCount := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then
      continue
    seen := seen.insert n
    let some decl := env.checked.get.find? n
      | throw <| IO.userError s!"Missing constant {n}"
    let some idx := env.getModuleIdxFor? n
      | throw <| IO.userError s!"Missing module for {n}"
    let modName := env.header.moduleNames[idx.toNat]!
    out.putStrLn s!"{n}\t{modName}"
    if decl.isUnsafe then
      unsafeCount := unsafeCount+1
      IO.println s!"unsafe declaration {n}"
    if decl matches .axiomInfo _ then
      assumptions := assumptions.insert n
    for dep in dependencies decl do
      edgeCount := edgeCount+1
      if !seen.contains dep then
        stack := stack.push dep
  let axs := assumptions.toArray.qsort Name.lt
  IO.println s!"root {start}"
  IO.println s!"visited {seen.toArray.size} kernel declarations, {edgeCount} direct references"
  IO.println s!"unsafe declarations {unsafeCount}"
  IO.println s!"axioms {axs}"
  let allowed := #["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  unless axs.size == allowed.size && allowed.all (fun n => assumptions.contains n) do
    throw <| IO.userError "Unexpected axiom set"
  unless unsafeCount == 0 do
    throw <| IO.userError "Unsafe declaration used"
  for forbidden in ["OMA.S_oeis_a385812.main", "OMA.solution", "LR.of_separate",
      "LR.density", "LR.nonsquare", "sorryAx"] do
    if seen.contains forbidden.toName then
      throw <| IO.userError s!"Unexpected dependency {forbidden}"
    IO.println s!"excludes {forbidden}"
  for required in ["OMA.S_oeis_a386525.semi", "OMA.S_oeis_a386525.runs_iff_blocks",
      "OMA.S_oeis_a386525.blocks", "OMA.S_oeis_a386525.product_law",
      "AffineElliott.Registration.separate", "AffineElliott.separate_observations", "New.grh",
      "LR.runs", "LR.partition_law", "LR.thin", "LR.bins", "LR.dyadLaw_of_separate",
      "LR.box_of_dyadLaw", "AffineElliott.Observation.mean", "AffineElliott.joint"] do
    unless seen.contains required.toName do
      throw <| IO.userError s!"Missing expected dependency {required}"
    IO.println s!"uses {required}"

def main (args : List String) : IO Unit := do
  let [modName, root, dest] := args
    | throw <| IO.userError "usage: lean --run Inspect.lean MODULE ROOT DEST"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := modName.toName }] {} (trustLevel := 0)
    (level := .private)
  IO.FS.withFile dest .write (inspect env root.toName)
