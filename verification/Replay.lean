import Lean
import Lean.Replay

/-! Run from the package root after the build. Only upstream imports
enter the starting environment. Project declarations are sent back to
the kernel with Lean.Environment.replay. -/
open Lean

def main (files : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if files.isEmpty then throw <| IO.userError "Pass the top-level source files as arguments"
  let mods := files.map fun f => (f.dropRight 5).toName
  unless mods.contains `Theorem1 do
    throw <| IO.userError "Theorem1 is missing from the file list"
  let mut deps : Array Import := #[]
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut defs := 0
  let mut proofs := 0
  let mut skip : Array Name := #[]
  let mut repeats := 0
  for m in mods do
    let (data, _) ← readModuleData (← findOLean m)
    for d in data.imports do
      unless mods.contains d.module || d.runtimeOnly do
        unless d.module.getRoot == `Mathlib || d.module.getRoot == `Init do
          throw <| IO.userError s!"Unrecognized external dependency {d.module}"
        unless deps.any (·.module == d.module) do
          deps := deps.push d
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skip := skip.push ci.name
        continue
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"Project axiom {ci.name}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"Unfinished declaration {ci.name}"
      if let some old := fresh[ci.name]? then
        unless old.type == ci.type && old.value? == ci.value? && old.levelParams == ci.levelParams do
          throw <| IO.userError s!"Inconsistent duplicate {ci.name}"
        repeats := repeats + 1
        continue
      if ci matches .thmInfo _ then proofs := proofs + 1
      if ci matches .defnInfo _ then defs := defs + 1
      fresh := fresh.insert ci.name ci
  let env ← importModules deps {} 0
  for (n, _) in fresh.toList do
    if env.contains n then throw <| IO.userError s!"Name already imported {n}"
  IO.println s!"Project modules {mods.length}, direct external imports {deps.size}"
  IO.println s!"Unique declarations {fresh.size}, including {defs} definitions and {proofs} theorems"
  IO.println s!"Identical repeats {repeats}, unsafe or partial declarations excluded {skip.size}"
  let checked ← env.replay fresh
  for (n, _) in fresh.toList do
    unless checked.contains n do throw <| IO.userError s!"Missing after replay {n}"
  let audit : CollectAxioms.M Unit := do
    for (n, _) in fresh.toList do
      CollectAxioms.collect n
  let (_, result) := (audit.run checked).run {}
  for n in skip do
    if result.visited.contains n then
      throw <| IO.userError s!"Skipped declaration in dependency closure {n}"
  for n in result.axioms do
    unless [`propext, `Quot.sound, `Classical.choice].contains n do
      throw <| IO.userError s!"Unexpected dependency {n}"
  IO.println s!"Axioms in the dependency closure {result.axioms}"
  IO.println "No excluded project declaration in that closure"
  for n in [`SpinGap.Theory.mass_gap, `SpinGap.Theory.operator_gap,
      `SpinGap.Theory.hamiltonian_bottom, `SpinGap.Theory.two_sided,
      `SpinGap.Theory.one_component, `SpinGap.Theory.direct_probe,
      `SpinGap.Theory.kl_gap, `SpinGap.Theory.kl_direct, `SpinGap.Theory.kl_exact,
      `SpinGap.Theory.shear_point, `SpinGap.Theory.shear_rest, `SpinGap.Theory.shear_gap,
      `SpinGap.Theory.packet_gap, `SpinGap.Theory.packet_exact, `SpinGap.Theory.window_criterion,
      `SpinGap.Theory.sharp_window, `SpinGap.Theory.fixed_shear, `SpinGap.Theory.uniform_scale_iff,
      `SpinGap.Theory.transfer_gap, `SpinGap.Theory.full_spectra,
      `SpinGap.Theory.contraction_iff, `SpinGap.Theory.local_gap, `SpinGap.Theory.charge_gap,
      `SpinGap.Theory.compact_shear, `SpinGap.Theory.approximate_shear,
      `SpinGap.Theory.positions_gap, `SpinGap.Theory.approximate_positions, `SpinGap.Theory.two_positions,
      `SpinGap.Theory.one_point, `SpinGap.Theory.point_gap,
      `SpinGap.Theory.momentum_gap] do
    unless fresh.contains n do throw <| IO.userError s!"Missing entry point {n}"
    IO.println s!"Checked {n}"
  IO.println "Project kernel replay passed"
