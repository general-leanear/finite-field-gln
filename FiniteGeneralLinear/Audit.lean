module

import FiniteGeneralLinear
import FiniteGeneralLinear.Examples
public meta import Batteries.Tactic.Lint
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
# Proof-dependency audit

Fail the build if a project declaration depends on `sorryAx`, a native decision
oracle, or any additional axiom. The three permitted axioms are Lean's standard
propositional extensionality, classical choice, and quotient soundness.

`scripts/check.sh` imports every module with `import all` before rerunning the
audit. Selection by defining module includes private and generated declarations,
as well as project declarations outside the `FiniteGeneralLinear` namespace.
-/

public meta section

open Lean Elab Command

/-- Check the axioms of all declarations defined in imported FiniteGeneralLinear modules. -/
elab "#audit_finite_general_linear_axioms" : command => do
  let names ← liftCoreM <| Batteries.Tactic.Lint.getDeclsInPackage `FiniteGeneralLinear
  if names.isEmpty then
    throwError "No FiniteGeneralLinear declarations were found for the axiom audit."
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on forbidden axiom {axiomName}"
  logInfo m!"Axiom audit passed for {names.size} project declarations."

#audit_finite_general_linear_axioms
