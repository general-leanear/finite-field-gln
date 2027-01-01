module

public import FiniteGeneralLinear.Whittaker.Patterns.PatternRoots

/-! # Replacing scalar pattern vertices by blocks of matrix entries

Pulling back a root relation along any map preserves closure and
irreflexivity. An indecomposable root pulls back to an entire rectangular
block of indecomposable roots. This is the block form of the same source
root-exchange patterns used in the recursive Speh
functional.

## References

- Related pullback of radical characters: Carmon2023, §4.1.1,
extending characters of unipotent
  radicals.
-/

@[expose] public section

namespace FiniteGeneralLinear.RootPattern

variable {m n : ℕ} (P : RootPattern m) (f : Fin n → Fin m)

/-- Pull a root pattern back along a coordinate map. -/
def comap : RootPattern n where
  rel x y := P.rel (f x) (f y)
  trans := P.trans
  irrefl x := P.irrefl (f x)

/-- Pullback of a root pattern preserves indecomposable roots in its image. -/
theorem indecomposable_comap (x y : Fin n) (h : P.Indecomposable (f x) (f y)) :
    (P.comap f).Indecomposable x y := fun z hz => h (f z) hz

end FiniteGeneralLinear.RootPattern
