# Whittaker models

[README](../README.md) · [Source directory](../FiniteGeneralLinear/Whittaker)

Import `FiniteGeneralLinear.Whittaker`. The declarations below use the
`FiniteGeneralLinear.Whittaker` namespace for complex representations.
The multiplicity and classification results assume a finite ground field
and a nontrivial additive character `ψ`.

## Vectors, functionals, and models

`vectors π ψ` is the eigenspace for the standard character of the upper
unipotent group. `functionals π ψ` is its space of character functionals.
`IsGeneric π ψ` means that the eigenspace is nonzero. `IsWhittakerType π ψ`
means that it has dimension one.

A nonzero character functional gives `modelMap`, whose functions satisfy
`W(ug)=ψ_U(u)W(g)`. Multiplicity one makes this induced-function realization
unique for a generic irreducible.

| Declaration | Result | Source |
| --- | --- | --- |
| `finrank_vectors_le_one` | Whittaker multiplicity at most one for an irreducible | [MultiplicityOne](../FiniteGeneralLinear/Whittaker/Models/MultiplicityOne.lean) |
| `irreducible_generic_whittakerType` | Whittaker dimension one for a generic irreducible | [MultiplicityOne](../FiniteGeneralLinear/Whittaker/Models/MultiplicityOne.lean) |
| `canonicalModelEquiv` | Realization of a generic irreducible in its Whittaker model | [MultiplicityOne](../FiniteGeneralLinear/Whittaker/Models/MultiplicityOne.lean) |
| `existsUnique_generic_of_cuspidalSupport` | Existence and uniqueness of the generic irreducible for a cuspidal support | [GenericClassification](../FiniteGeneralLinear/Whittaker/Classification/GenericClassification.lean) |

## Bessel functions

The Bessel function is a character average with left and right unipotent
covariance. Its value at the identity is the Whittaker dimension and is
one for a generic irreducible. The support theorems constrain the weights
of supported monomial matrices and show that the restriction to the
mirabolic is supported on the upper unipotent subgroup.
[Bessel](../FiniteGeneralLinear/Whittaker/Models/Bessel.lean)

Character orthogonality gives an expansion of bi-Whittaker functions in
irreducible Bessel functions.
[BesselExpansion](../FiniteGeneralLinear/Whittaker/Models/BesselExpansion.lean)

Changing `ψ` by a nonzero field scalar transports vectors and functions by a
diagonal matrix. Taking contragredients changes `ψ` to `−ψ`; see
[ModelScaling](../FiniteGeneralLinear/Whittaker/Models/ModelScaling.lean) and
[DualModels](../FiniteGeneralLinear/Whittaker/Models/DualModels.lean).

## Derivatives and parabolic induction

The Bernstein–Zelevinsky functors `psiPlus`, `psiMinus`, `phiPlus`, and
`phiMinus` are defined on the mirabolic representation models. Their
adjunctions, exactness, and splitting reconstruct a representation from its
derivatives. The top derivative is its Whittaker space. Cuspidal vanishing
then proves genericity of positive-degree cuspidals and identifies their
irreducible mirabolic restriction.

[DerivativeDecomposition](../FiniteGeneralLinear/Whittaker/Derivatives/DerivativeDecomposition.lean) gives
the reconstruction equivalence. [CuspidalGeneric](../FiniteGeneralLinear/Whittaker/Classification/CuspidalGeneric.lean)
and [CuspidalRestriction](../FiniteGeneralLinear/Whittaker/Derivatives/CuspidalRestriction.lean) give the
cuspidal applications.

[CuspidalDegree](../FiniteGeneralLinear/Whittaker/Classification/CuspidalDegree.lean) gives the cuspidal
degree as a product of `q^j - 1` and evaluates the group-order quotient used
in the Hecke relation. [GenericDimension](../FiniteGeneralLinear/Whittaker/Classification/GenericDimension.lean)
proves the mirabolic lower bound for every generic representation. These
dimension arguments use the actual mirabolic models and require no Green
or Macdonald character formulas.

Whittaker dimension is multiplicative under parabolic induction. A product of
generic irreducibles has a unique generic constituent. Its cuspidal support is
the multiset sum of the inducing supports.
[ParabolicMultiplicity](../FiniteGeneralLinear/Whittaker/Classification/ParabolicMultiplicity.lean) ·
[CuspidalSupportProduct](../FiniteGeneralLinear/ParabolicInduction/Support/CuspidalSupportProduct.lean)

The main sources are Carmon2023, Moshe2008, and the Math 738 notes.
[References](../README.md)
