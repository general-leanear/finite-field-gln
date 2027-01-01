# Finite groups and parabolic induction

[README](../README.md)

Import `FiniteGeneralLinear.FiniteGroup` for finite-group constructions or
`FiniteGeneralLinear.ParabolicInduction` for their applications to general
linear groups. The declarations below are in `FiniteGeneralLinear` and its
subnamespaces.

## Finite-group constructions

A character Jacquet space is the eigenspace for the specified subgroup
character. When the subgroup order is invertible in the coefficient field,
the normalized average projects onto this eigenspace.

Induced functions satisfy `f(hg) = ρ(h)f(g)`, with the ambient group acting
by right translation. For finite groups the library identifies Mathlib's
coinduction model with induction. In arbitrary characteristic, the coset
description gives Frobenius reciprocity and pairs an induced representation
nondegenerately with the induction of its contragredient. The geometric Mackey
convention uses `K\G/H` and stabilizer pairs satisfying `ag = gb`. The
characteristic-zero Mackey convolution is the full group sum divided by the
inducing subgroup order.

| Construction | Source entry point |
| --- | --- |
| Character eigenspaces and their projections | [CharacterSpaces](../FiniteGeneralLinear/FiniteGroup/CharacterSpaces/CharacterSpaces.lean) |
| Induction and Frobenius reciprocity | [Induction](../FiniteGeneralLinear/FiniteGroup/Induction/Induction.lean), [InductionCosetAdjunction](../FiniteGeneralLinear/FiniteGroup/Induction/InductionCosetAdjunction.lean) |
| Contragredient of finite induction | [DualFunctors](../FiniteGeneralLinear/FiniteGroup/Duality/DualFunctors.lean), [InductionDualPairing](../FiniteGeneralLinear/FiniteGroup/Induction/InductionDualPairing.lean) |
| Double-coset decomposition and convolution | [Mackey](../FiniteGeneralLinear/FiniteGroup/Mackey/Mackey.lean), [MackeyAlgebra](../FiniteGeneralLinear/FiniteGroup/Mackey/MackeyAlgebra.lean) |
| Irreducible characters and multiplicities | [IrreducibleCharacters](../FiniteGeneralLinear/FiniteGroup/Characters/IrreducibleCharacters.lean), [Multiplicity](../FiniteGeneralLinear/FiniteGroup/Constituents/Multiplicity.lean) |
| Root exchange | [RootExchangeTheorem](../FiniteGeneralLinear/FiniteGroup/RootExchange/RootExchangeTheorem.lean) |

## Jacquet modules on Mackey cells

For a surjection `P → L`, the kernel-fixed vectors carry an action of `L`.
On coinduction, the double-coset projections descend to the Jacquet module.
Each piece is induced from the image of its conjugate intersection subgroup
in `L`, with inducing coefficients given by Jacquet restriction on that
intersection. This description works in arbitrary characteristic.
[Mackey projections](../FiniteGeneralLinear/FiniteGroup/Mackey/CoinductionMackeyOrbits.lean) ·
[Induction on each piece](../FiniteGeneralLinear/FiniteGroup/Mackey/CoinductionMackeyJacquetInduction.lean)

An irreducible subquotient of the Jacquet module occurs on a single piece.
If the stabilizer of that piece maps onto `L`, evaluation at the double-coset
representative is injective and retains the original inducing action after
restriction to the intersection.
[Subquotients on a piece](../FiniteGeneralLinear/FiniteGroup/Mackey/CoinductionMackeyConstituents.lean) ·
[Evaluation on a piece](../FiniteGeneralLinear/FiniteGroup/Mackey/CoinductionMackeyJacquetEvaluation.lean)

Subquotient occurrence is transitive and is preserved by restriction,
finite induction, and external tensor products. Jacquet restriction also
preserves it when the kernel order is invertible in the coefficient field.
[Subquotients](../FiniteGeneralLinear/FiniteGroup/Constituents/Subquotients.lean) ·
[Induction](../FiniteGeneralLinear/FiniteGroup/Constituents/SubquotientInduction.lean) ·
[Tensor products](../FiniteGeneralLinear/FiniteGroup/TensorProducts/SubquotientTensorFamily.lean) ·
[Jacquet restriction](../FiniteGeneralLinear/FiniteGroup/Constituents/SubquotientJacquet.lean)

## General linear groups

A `Composition n` specifies the ordered blocks of a parabolic. A
`BlockDecomposition n` also specifies their coordinates. The diagonal-block
projection gives the Levi quotient and its kernel gives the unipotent radical.
`parabolicProduct` inflates a family of representations to the parabolic and
induces to `GL_n(F)`.

The Bruhat decomposition is parametrized by nonnegative matrices with the
prescribed row and column margins. Over an algebraically closed coefficient
field of characteristic zero, the tabular formula expresses intertwining
multiplicity as a sum over these matrices and the irreducible factors in
their cells, including zero-sized cells.

| Result | Source entry point |
| --- | --- |
| Parabolics, Levi factors, and coordinates | [MatrixGroups](../FiniteGeneralLinear/Core/MatrixGroups.lean), [LeviDecomposition](../FiniteGeneralLinear/Core/LeviDecomposition.lean) |
| Induction in stages and commutativity | [ParabolicAssociativity](../FiniteGeneralLinear/ParabolicInduction/Products/ParabolicAssociativity.lean), [ParabolicCommutativity](../FiniteGeneralLinear/ParabolicInduction/Products/ParabolicCommutativity.lean) |
| Parameter matrices and Bruhat uniqueness | [ParameterMatrices](../FiniteGeneralLinear/ParabolicInduction/Bruhat/ParameterMatrices.lean), [BruhatUniqueness](../FiniteGeneralLinear/ParabolicInduction/Bruhat/BruhatUniqueness.lean) |
| Tabular multiplicity formula | [TabularFormula](../FiniteGeneralLinear/ParabolicInduction/Mackey/TabularFormula.lean) |

Matrix and permutation indices start at zero. The checked examples include
the parameter matrix and permutation printed on page 22 of Carmon's thesis.
[Examples.lean](../FiniteGeneralLinear/Examples.lean)

## Coordinate flags

An ordered block parabolic stabilizes the coordinate flag formed by taking
successive unions of its blocks. Ordered labels on an arbitrary finite
coordinate set give a block decomposition that retains empty label fibers.
The Levi projection reads the action on successive flag quotients.
[BlockFlags](../FiniteGeneralLinear/ParabolicInduction/Blocks/BlockFlags.lean) ·
[LabeledBlocks](../FiniteGeneralLinear/ParabolicInduction/Blocks/LabeledBlocks.lean) ·
[BlockFlagUnipotent](../FiniteGeneralLinear/ParabolicInduction/Blocks/BlockFlagUnipotent.lean)

Bruhat factorization gives simultaneous coordinates for the row and column
flags. Normalization retains the original labels and empty flag stages.
Coordinate subspaces and their quotients have bases indexed by the original
and complementary coordinates, respectively.
[NormalizedBruhatFlagCoordinates](../FiniteGeneralLinear/ParabolicInduction/Bruhat/NormalizedBruhatFlagCoordinates.lean) ·
[CoordinateSubquotients](../FiniteGeneralLinear/LinearAlgebra/CoordinateSubquotients.lean)

## Cuspidal support

`IsCuspidal` is vanishing of proper standard Jacquet spaces. Over an
algebraically closed coefficient field of characteristic zero,
`cuspidalSupport` gives the multiset of degree-labelled irreducible cuspidal
classes of an irreducible representation. Rank zero has empty support.

[CuspidalSupport](../FiniteGeneralLinear/ParabolicInduction/Support/CuspidalSupport.lean) proves existence
and uniqueness. [CuspidalSupportProduct](../FiniteGeneralLinear/ParabolicInduction/Support/CuspidalSupportProduct.lean)
proves additivity for irreducible parabolic constituents with irreducible
inducing factors. This irreducibility hypothesis is needed in Carmon's
Corollary 3.27.

[DisjointSupportCriterion](../FiniteGeneralLinear/ParabolicInduction/Support/DisjointSupportCriterion.lean)
characterizes irreducibility of a product of irreducibles by pairwise disjoint
cuspidal supports. [HomogeneousFactorization](../FiniteGeneralLinear/ParabolicInduction/Support/HomogeneousFactorization.lean)
groups an irreducible into its uniquely determined homogeneous factors.

For cuspidal inducing data in nondefining characteristic, see the
[modular guide](modular.md#cuspidal-inducing-data).

The main source is Carmon2023, Chapters 2–3. [References](../README.md)
