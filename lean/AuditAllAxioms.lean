import Lean
import SharpOperatorGap

/-!
Kernel-exhaustive axiom audit over every `thmInfo` declaration in the
`SharpOperatorGap` namespace. Fails with a non-zero exit code if any theorem
depends on an axiom outside `[propext, Classical.choice, Quot.sound]` (for
example `sorryAx`, `Lean.ofReduceBool`, or any custom axiom).

Usage:
    cd lean && taskset -c 0-3 lake env lean AuditAllAxioms.lean
-/

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name :=
    Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]
  let mut thmCount := 0
  let mut bad : Array (Name × List Name) := #[]
  for (n, info) in env.constants.toList do
    if n.getRoot == `SharpOperatorGap then
      match info with
      | .thmInfo _ =>
        thmCount := thmCount + 1
        let axs ← Lean.collectAxioms n
        let badAxs := axs.toList.filter (fun a => !allowed.contains a)
        if !badAxs.isEmpty then
          bad := bad.push (n, badAxs)
      | _ => pure ()
  IO.println s!"Audited {thmCount} SharpOperatorGap theorems; non-standard axiom count = {bad.size}"
  if !bad.isEmpty then
    for (n, axs) in bad do
      IO.println s!"  NON-STANDARD AXIOMS in {n}: {axs}"
    throwError "Axiom audit failed: found {bad.size} theorem(s) with non-standard axioms"
