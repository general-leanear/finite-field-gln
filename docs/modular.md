# Modular representation theory

[README](../README.md) · [Source directory](../FiniteGeneralLinear/Modular)

Import `FiniteGeneralLinear.Modular` for this chapter. The inducing-data API
is in `FiniteGeneralLinear.ModularCuspidalData`, and the general constructions
are in `FiniteGeneralLinear` and its subnamespaces.

## Coefficient fields and Jacquet modules

Let `F` be a finite field of order `q` and `k` the coefficient field. The
nondefining-characteristic hypothesis is `(Nat.card F : k) ≠ 0`. It makes the
orders of the unipotent radicals invertible in `k` since they are powers of
`q`.

The Jacquet module for a quotient is the kernel-fixed space with the
induced quotient action. Inflation is left adjoint to this construction in
arbitrary characteristic. When the kernel is finite and its order is nonzero
in `k`, averaging gives the other adjunction and makes Jacquet restriction
exact. The construction works for surjective quotient maps, including
nonsplit extensions. [SurjectiveJacquet](../FiniteGeneralLinear/FiniteGroup/Jacquet/SurjectiveJacquet.lean)

| Result | Source entry point |
| --- | --- |
| Jacquet adjunction for block parabolic induction in nondefining characteristic | [ModularParabolicAdjunction](../FiniteGeneralLinear/Modular/Jacquet/ModularParabolicAdjunction.lean) |
| Jacquet vanishing for cuspidal representations along proper block parabolics | [ModularCuspidalVanishing](../FiniteGeneralLinear/Modular/Jacquet/ModularCuspidalVanishing.lean) |
| Fixed-vector vanishing for the contragredient when the subgroup order is invertible | [ModularJacquetDualVanishing](../FiniteGeneralLinear/Modular/Jacquet/ModularJacquetDualVanishing.lean) |
| Irreducible subrepresentations and quotients of nonzero finite-dimensional representations | [ModularConstituents](../FiniteGeneralLinear/Modular/Constituents/ModularConstituents.lean) |
| Finite-dimensional irreducibles of a finite product as quotients of external tensor products of irreducibles | [ModularFamilyConstituents](../FiniteGeneralLinear/Modular/Constituents/ModularFamilyConstituents.lean) |
| Compatibility of finite induction and external tensor products in arbitrary characteristic | [ModularTensorInduction](../FiniteGeneralLinear/Modular/Constituents/ModularTensorInduction.lean) |

Over an algebraically closed field, the external tensor product of
finite-dimensional irreducibles is irreducible in every characteristic.
The quotient in the product result is then an equivalence.
[TensorFamilyIrreducibles](../FiniteGeneralLinear/FiniteGroup/TensorFamilies/TensorFamilyIrreducibles.lean)

## Cuspidal inducing data

`ModularCuspidalData F k n` records ordered blocks of positive size and an
irreducible cuspidal isomorphism class per block. The function `D.classes`
gives the multiset of degree-labelled classes. `D.Supports ρ` means that
`ρ` is a subquotient of `D.induced`, and `D.Embeds ρ` means that it embeds
in that induction. [ModularCuspidalData](../FiniteGeneralLinear/Modular/CuspidalData/ModularCuspidalData.lean)

In nondefining characteristic every finite-dimensional irreducible has
cuspidal subquotient data. Over an algebraically closed coefficient field
it has cuspidal embedding data as well. Both results include rank zero,
using the empty datum.
[Subquotient existence](../FiniteGeneralLinear/Modular/CuspidalData/ModularCuspidalSupportExistence.lean) ·
[Embedding existence](../FiniteGeneralLinear/Modular/CuspidalData/ModularCuspidalEmbedding.lean)

```lean
import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalSupportExistence

open FiniteGeneralLinear

example {F k V : Type*} [Field F] [Finite F] [Field k] {n : ℕ}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ]
    (hq : (Nat.card F : k) ≠ 0) :
    ∃ D : ModularCuspidalData F k n, D.Supports ρ :=
  exists_modular_cuspidal_inducing_data hq ρ
```

| Operation | Source entry point |
| --- | --- |
| Reduce a noncuspidal irreducible to proper parabolic induction with irreducible Levi data | [ModularCuspidalConstituent](../FiniteGeneralLinear/Modular/CuspidalData/ModularCuspidalConstituent.lean), [ModularInducingData](../FiniteGeneralLinear/Modular/Constituents/ModularInducingData.lean) |
| Refine inducing data by induction in stages and add the multisets of labels | [ModularCuspidalRefinement](../FiniteGeneralLinear/Modular/CuspidalData/ModularCuspidalRefinement.lean), [ModularCuspidalPair](../FiniteGeneralLinear/Modular/CuspidalData/ModularCuspidalPair.lean) |
| Obtain the Levi tensor product as a Jacquet quotient from an embedding, over an algebraically closed field in nondefining characteristic | [ModularCuspidalJacquet](../FiniteGeneralLinear/Modular/CuspidalData/ModularCuspidalJacquet.lean) |
| Dualize the data in nondefining characteristic and turn an embedding into a surjection from the dual induction | [ModularCuspidalDuality](../FiniteGeneralLinear/Modular/CuspidalData/ModularCuspidalDuality.lean) |
| Transport embeddings and rank-one labels through determinant twists and duality | [ModularCuspidalTwist](../FiniteGeneralLinear/Modular/CuspidalData/ModularCuspidalTwist.lean), [ModularCuspidalDualLabels](../FiniteGeneralLinear/Modular/CuspidalData/ModularCuspidalDualLabels.lean) |

The multiset in this chapter belongs to the specified inducing data.
For the canonical support of an irreducible in characteristic zero, see
[cuspidal support](finite-groups.md#cuspidal-support).

## Bruhat cells and determinant characters

A Bruhat table row splits when it has positive entries in more than one
column. For cuspidal inducing factors, a split row forces the fixed space for
the kernel of the column Levi map to vanish. On an unsplit table the column
kernel has trivial row Levi image. The corresponding Jacquet piece is
induced from a product of column parabolics with the original row action.
[Split-row vanishing](../FiniteGeneralLinear/Modular/Jacquet/ModularCuspidalDataIntersections.lean) ·
[Unsplit rows](../FiniteGeneralLinear/ParabolicInduction/Mackey/UnsplitRows.lean) ·
[Unsplit cell induction](../FiniteGeneralLinear/Modular/Jacquet/ModularUnsplitCellInduction.lean)

On these unsplit tables, the diagonal cell actions determine the row Levi
action. Prescribed row actions lift to the Bruhat intersection, fixing
each column whose rows are fixed.
[Unsplit cell actions](../FiniteGeneralLinear/ParabolicInduction/Mackey/UnsplitCellActions.lean) ·
[Unsplit row lifts](../FiniteGeneralLinear/ParabolicInduction/Mackey/UnsplitRowLifts.lean)

On an unsplit table, a column of size one is supplied by a whole row of size one.
Tracking an irreducible Jacquet subquotient to its Mackey cell therefore
detects the corresponding determinant character in the original inducing
labels. [Unit-column support](../FiniteGeneralLinear/Modular/Determinant/ModularUnitColumnSupport.lean)

| Result | Source entry point |
| --- | --- |
| Construct inducing data for `α ∘ det` on `GLₙ(F)` with `n` copies of the rank-one label | [ModularDeterminantCuspidalData](../FiniteGeneralLinear/Modular/Determinant/ModularDeterminantCuspidalData.lean) |
| Identify every label in determinant embedding data over an algebraically closed field in arbitrary characteristic | [ModularDeterminantSupport](../FiniteGeneralLinear/Modular/Determinant/ModularDeterminantSupport.lean) |
| Identify the same labels for a determinant subquotient and exhibit an embedding into the same induction, over an algebraically closed field in nondefining characteristic | [ModularDeterminantSubquotientSupport](../FiniteGeneralLinear/Modular/Determinant/ModularDeterminantSubquotientSupport.lean) |
| Trace a rank-one target label back to specified source embedding data via a nonzero intertwiner | [ModularRankOneSupportComparison](../FiniteGeneralLinear/Modular/Determinant/ModularRankOneSupportComparison.lean) |
| Detect a rank-one label from a positive-dimensional determinant block, including a determinant twist on one block with an irreducible factor on another | [ModularDeterminantBlockSupport](../FiniteGeneralLinear/Modular/Determinant/ModularDeterminantBlockSupport.lean), [ModularDeterminantQuotientSupport](../FiniteGeneralLinear/Modular/Determinant/ModularDeterminantQuotientSupport.lean) |

The intertwiner comparisons use an algebraically closed coefficient field
in nondefining characteristic. The complete-flag argument for determinant
subquotients first forces the inducing blocks to have size one, then
identifies the character on both sides of a matching Bruhat cell.
[Complete-flag fixed vectors](../FiniteGeneralLinear/Modular/Jacquet/ModularCuspidalBorel.lean) ·
[Determinant comparison on matching cells](../FiniteGeneralLinear/Modular/Determinant/ModularDeterminantCells.lean)
