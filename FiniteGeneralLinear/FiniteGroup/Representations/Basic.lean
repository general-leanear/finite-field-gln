module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Basic.Complex.Basic

/-!
# Conventions for Carmon's thesis

Representations use mathlib's `Representation` and `Rep`. Results are stated over
general coefficient rings when possible; the thesis specializes them to `ℂ`.
Induction uses equivariant functions with **right** translation, as in §2.1.
-/

@[expose] public section

namespace FiniteGeneralLinear

/-- A one-dimensional multiplicative character, with nonzero values. -/
abbrev Character (k G : Type*) [CommRing k] [Group G] := G →* kˣ

end FiniteGeneralLinear
