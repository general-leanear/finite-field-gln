# Representation theory of GLₙ(F_q)

This Lean 4 library develops finite-group representation theory, parabolic
induction and Jacquet functors for finite general linear groups, cuspidal
support, and Whittaker models. It also constructs cuspidal inducing data in
nondefining coefficient characteristic.

The main tabular-multiplicity and canonical-support theorems use an algebraically
closed coefficient field of characteristic zero. The modular existence results
assume `(Nat.card F : k) ≠ 0`. Embedding existence also requires algebraic
closure. Modular inducing data records specified subquotient or embedding data.
Whittaker multiplicity one and generic classification use complex coefficients
and a nontrivial additive character.

| Chapter import | Contents | Guide |
| --- | --- | --- |
| [FiniteGeneralLinear.Core](FiniteGeneralLinear/Core.lean) | Compositions, matrix groups and permutation combinatorics | [Finite groups](docs/finite-groups.md) |
| [FiniteGeneralLinear.LinearAlgebra](FiniteGeneralLinear/LinearAlgebra.lean) | Matrix and tensor constructions, trace pairings and flags | [Coordinate flags](docs/finite-groups.md#coordinate-flags) |
| [FiniteGeneralLinear.FiniteGroup](FiniteGeneralLinear/FiniteGroup.lean) | Characters, induction, Mackey theory, Jacquet spaces and root exchange | [Finite groups](docs/finite-groups.md) |
| [FiniteGeneralLinear.ParabolicInduction](FiniteGeneralLinear/ParabolicInduction.lean) | Bruhat decomposition, tabular multiplicities and cuspidal support | [Parabolic induction](docs/finite-groups.md#general-linear-groups) |
| [FiniteGeneralLinear.Modular](FiniteGeneralLinear/Modular.lean) | Cuspidal data, cell comparisons and determinant labels | [Modular theory](docs/modular.md) |
| [FiniteGeneralLinear.Whittaker](FiniteGeneralLinear/Whittaker.lean) | Models, derivatives, cuspidal degrees and generic classification | [Whittaker theory](docs/whittaker.md) |

Import `FiniteGeneralLinear` for the full library. Topic imports such as
`FiniteGeneralLinear.FiniteGroup.Jacquet` give smaller entry points. Mathematical
declaration names remain in `FiniteGeneralLinear` and its existing subnamespaces.
[Examples](FiniteGeneralLinear/Examples.lean) and the
[related repositories](docs/repositories.md) give further uses.

Two generic irreducible characters with the same cuspidal support coincide.

```lean
import FiniteGeneralLinear.Whittaker

open FiniteGeneralLinear

example {F : Type*} [Field F] [Finite F] {n : ℕ}
    (χ η : IrreducibleCharacter ℂ (GeneralLinear n F))
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (hχ : Whittaker.IsGeneric χ.representation ψ)
    (hη : Whittaker.IsGeneric η.representation ψ)
    (h : cuspidalSupport χ.representation = cuspidalSupport η.representation) : χ = η :=
  Whittaker.generic_character_eq_of_support_eq χ η ψ hψ hχ hη h
```

Induced functions satisfy `f(hg) = ρ(h)f(g)` and the group acts by right
translation. Character Jacquet spaces are eigenspaces. Quotient Jacquet
restriction acts on kernel-fixed vectors. Its exactness theorems state the
required invertibility of the kernel order. Matrix indices start at zero.
The trivial additive character is `0`, and Fourier normalizations use reciprocal
square roots.

Install Git, [elan](https://github.com/leanprover/elan), Bash and Python 3.11 or
newer. Lean and Mathlib are pinned to `v4.37.1` in the
[toolchain](lean-toolchain), [configuration](lakefile.toml) and
[manifest](lake-manifest.json). From this repository, run the following commands.

```sh
lake exe cache get
bash scripts/check.sh
```

The check runs Python regressions, builds the source, compiles documentation
examples and audits declaration dependencies. Use `bash scripts/check.sh --structure-only`
to check ownership, links and import boundaries without a Lean build.
Keep module documentation and source references with each mathematical
construction. First-party legal notices are centralized in [LICENSE](LICENSE).

GitHub CI runs the complete checks on pushes to `main` and on pull requests.
Pushing the `vinit-lean-4.37.1` tag runs the release build and publishes Linux x86-64
Lake caches in the `vinit-lean-4.37.1` release, with checksums and exact dependency
metadata. A matching push to `main` skips the duplicate build. Publishing uses GitHub's built-in token and needs no repository secrets.

After cloning the released source, restore Mathlib and this library's cache with
`lake exe cache get` and `lake build :release`. A downstream Git dependency
prefers the matching release cache automatically. See
[Lake release builds](https://lean-lang.org/doc/reference/4.37.1/Build-Tools-and-Distribution/Lake/#github-release-builds)
for platform requirements and source-build fallback.

These reference keys are used in module and declaration documentation.

| Key | Reference |
| --- | --- |
| `Carmon2023` | Oded Carmon, *Shalika Vectors for Irreducible Representations of GLₙ over a Finite Field*, M.Sc. thesis, Tel Aviv University (2023) |
| `Moshe2008` | Asael Moshe, *Representations of GL(F), When F Is a Finite Field*, M.Sc. thesis, Tel Aviv University (2008) |
| `Math738Lectures` | Elad Zelingher, *Topics in Representation Theory: Constructions of Gamma Factors*, Math 738 lecture notes |
| `Roditty2010` | Edva-Aida Roditty, *On Gamma Factors and Bessel Functions for Representations of General Linear Groups over Finite Fields*, M.Sc. thesis, Tel Aviv University (2010) |
| `SilbergerZink2000` | Allan J. Silberger and Ernst-Wilhelm Zink, *The Characters of the Generalized Steinberg Representations of Finite General Linear Groups on the Regular Elliptic Set*, Transactions of the American Mathematical Society 352 (2000), no. 7, 3339–3356. [DOI](https://doi.org/10.1090/S0002-9947-00-02454-5) |
| `SoudryZelingher2023` | David Soudry and Elad Zelingher, *On Gamma Factors for Representations of Finite General Linear Groups*, Essential Number Theory 2 (2023), no. 1, 45–82. [DOI](https://doi.org/10.2140/ent.2023.2.45) |
| `CarmonZelingher2026` | Oded Carmon and Elad Zelingher, *On Ginzburg–Kaplan Gamma Factors and Bessel–Speh Functions for Finite General Linear Groups*, Tunisian Journal of Mathematics 8 (2026), no. 1, 59–108. [DOI](https://doi.org/10.2140/tunis.2026.8.59) |

The project uses the [MIT license](LICENSE).
