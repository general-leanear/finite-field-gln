# Related Lean repositories

[README](../README.md)

The packages below formalize related results for finite general linear groups
and their applications.

| Repository | Contents | Main import |
| --- | --- | --- |
| [finite-general-linear-lean](../README.md) | Shared representation theory, parabolic induction, modular inducing data, and Whittaker models | `FiniteGeneralLinear` |
| [finite-local-factors-lean](https://github.com/darkl/finite-local-factors-lean) | Godement–Jacquet, JPSS, Shahidi, and generic tensor product factors and converse theorems | `LocalFactors` |
| [carmon-thesis-lean](https://github.com/darkl/carmon-thesis-lean) | Zelevinsky, Shalika, Speh, Steinberg, and Hecke constructions from Carmon’s thesis | `CarmonThesis` |
| [macdonald-characteristic-lean](https://github.com/general-leanear/green-macdonald-gln) | Characteristic map, Green theory, symmetric functions, and Hall algebras | `Macdonald` |
| [macdonald-correspondence-lean](https://github.com/darkl/macdonald-correspondence-lean) | Macdonald parameters, cuspidal character labels, and character-side Speh and Silberger–Zink comparisons | `MacdonaldCorrespondence` |
| [carmon-zelingher-lean](https://github.com/darkl/carmon-zelingher-lean) | Ginzburg–Kaplan theory, Appendix A, and the generic tensor product comparison | `CarmonZelingher` |
| [shintani-lift-lean](https://github.com/darkl/shintani-lift-lean) | Shintani lift and its parameter formula | `ShintaniLift` |
| [explicit-gamma-factors-lean](https://github.com/darkl/explicit-gamma-factors-lean) | Green-formula evaluations, Kondo's formula, Bessel values, and epsilon-zero comparisons | `ExplicitGamma` |
| [girsch-zelingher-lean](https://github.com/darkl/girsch-zelingher-lean) | Finite-field doubling, multiplicity one, and non-abelian Jacobi sums | `GirschZelingher` |
| [matrep-lean](https://github.com/darkl/matrep-lean) | Rank ideals, simple modules, and Schur–Weyl duality for finite matrix monoids | `Matrep` |
| [godement-jacquet-finite-field-lean](https://github.com/darkl/godement-jacquet-finite-field-lean) | Godement–Jacquet theory for finite matrix monoids | `MonoidGJ` |
| [bessel-functions-lean](https://github.com/darkl/bessel-functions-lean) | Bessel functions, exotic matrix sums and modified Hall–Littlewood formulas | `BesselFunctions` |

## Dependencies and builds

Arrows point from a direct prerequisite to its application.

```mermaid
flowchart TD
  R[FiniteGeneralLinear] --> C[CarmonThesis]
  R --> L[LocalFactors]
  R --> P[MacdonaldCorrespondence]
  M[Macdonald] --> P
  C --> P
  C --> G[CarmonZelingher]
  L --> G
  M --> S[ShintaniLift]
  P --> S
  C --> S
  L --> S
  M --> E[ExplicitGamma]
  P --> E
  L --> E
  G --> E
  S --> E
  R --> D[GirschZelingher]
  R --> T[Matrep]
  M --> T
  P --> T
  T --> J[MonoidGJ]
  L --> J
  E --> B[BesselFunctions]
```

The diagram shows direct dependencies among the listed projects. Build
`FiniteGeneralLinear` from a single checkout. When building downstream
projects with Lake path dependencies, place the prerequisite checkouts
beside the downstream project using the directory names in its README.

## Source ownership

Public mathematical namespaces usually follow the package names in the
table. The `Shintani` namespace belongs to `shintani-lift-lean`. Its parameter
modules also extend `MacdonaldCorrespondence.SchurFamily`,
`MacdonaldCorrespondence.Parameter`, and `MacdonaldCorrespondence.CuspidalCharacterLabel`.

Carmon’s thesis constructions build on `FiniteGeneralLinear`.
`MacdonaldCorrespondence` contains Green labels, explicit cuspidal character
bridges, and comparisons of Speh and Steinberg representations with their
Macdonald characters. Its `SpehComparison` extension combines Carmon’s
constructions, Silberger–Zink’s results, and the characteristic map.

In `carmon-zelingher-lean`, `CarmonZelingher` imports the main manuscript.
`GinzburgKaplan.Appendix` and `GinzburgKaplan.Comparison` import the appendix
and comparison. `CarmonZelingher.Complete` collects all three. Appendix
declarations use `GinzburgKaplan.Appendix` and build on the thesis’s Hecke
constructions. Comparison declarations use `GinzburgKaplan.Comparison`
and its subnamespaces.
