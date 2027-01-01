module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.ExternalTensor

/-!
# Irreducible representations of a product

An irreducible representation of `G × H` is an external tensor product of
irreducibles. The proof constructs the second factor inside the multiplicity
space for the first factor, then uses the evaluation map and Schur's lemma.

## References

- Carmon2023, Theorem 3.15 (irreducible representations of product
Levi groups in the tabular
  formula).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped TensorProduct MonoidAlgebra

variable {k G H U V W : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The second group commutes with the restriction to the first group. -/
def productCommutingAction (ρ : Representation k (G × H) V) (h : H) :
    Representation.IntertwiningMap (ρ.comp (MonoidHom.inl G H))
      (ρ.comp (MonoidHom.inl G H)) where
  toLinearMap := ρ (1, h)
  isIntertwining' g := by
    ext v
    change ρ (1, h) (ρ (g, 1) v) = ρ (g, 1) (ρ (1, h) v)
    simp [← Module.End.mul_apply, ← map_mul]

/-- The action of `H` on `Hom_G(σ,ρ|_G)`. -/
def multiplicityRepresentation (σ : Representation k G U) (ρ : Representation k (G × H) V) :
    Representation k H (Representation.IntertwiningMap σ (ρ.comp (MonoidHom.inl G H))) where
  toFun h := Representation.IntertwiningMap.llcomp σ (ρ.comp (MonoidHom.inl G H))
    (ρ.comp (MonoidHom.inl G H)) (productCommutingAction ρ h)
  map_one' := by
    ext A v
    change ρ 1 (A v) = A v
    rw [ρ.map_one]
    rfl
  map_mul' h l := by
    ext A v
    change ρ (1, h * l) (A v) = ρ (1, h) (ρ (1, l) (A v))
    simp [← Module.End.mul_apply, ← map_mul]

@[simp]
theorem multiplicityRepresentation_apply (σ : Representation k G U)
    (ρ : Representation k (G × H) V) (h : H)
    (A : Representation.IntertwiningMap σ (ρ.comp (MonoidHom.inl G H))) (u : U) :
    multiplicityRepresentation σ ρ h A u = ρ (1, h) (A u) := rfl

/-- Evaluation on the first factor and a vector in its multiplicity space. -/
def productEvaluation (σ : Representation k G U) (ρ : Representation k (G × H) V)
    (τ : Representation k H W) (j : τ.IntertwiningMap (multiplicityRepresentation σ ρ)) :
    (externalTensor σ τ).IntertwiningMap ρ where
  toLinearMap := TensorProduct.lift
    { toFun u :=
        { toFun w := j w u
          map_add' := by intros; simp
          map_smul' := by intros; simp }
      map_add' := by intros; ext w; exact map_add (j w) _ _
      map_smul' := by intros; ext w; exact map_smul (j w) _ _ }
  isIntertwining' gh := by
    rcases gh with ⟨g, h⟩
    ext u w
    change j (τ h w) (σ g u) = ρ (g, h) (j w u)
    rw [j.isIntertwining, multiplicityRepresentation_apply, (j w).isIntertwining]
    change ρ (1, h) (ρ (g, 1) (j w u)) = ρ (g, h) (j w u)
    simp [← Module.End.mul_apply, ← map_mul]

@[simp]
theorem productEvaluation_tmul (σ : Representation k G U) (ρ : Representation k (G × H) V)
    (τ : Representation k H W) (j : τ.IntertwiningMap (multiplicityRepresentation σ ρ))
    (u : U) (w : W) : productEvaluation σ ρ τ j (u ⊗ₜ[k] w) = j w u := rfl

theorem productEvaluation_ne_zero (σ : Representation k G U) (ρ : Representation k (G × H) V)
    (τ : Representation k H W) (j : τ.IntertwiningMap (multiplicityRepresentation σ ρ))
    (hj : j ≠ 0) : productEvaluation σ ρ τ j ≠ 0 := by
  intro hz
  apply hj
  apply Representation.IntertwiningMap.ext
  ext w u
  exact congrArg (fun A : (externalTensor σ τ).IntertwiningMap ρ => A (u ⊗ₜ[k] w)) hz

/-- Every finite-dimensional irreducible representation of `G × H` is an external
tensor product, with both factors constructed as actual subrepresentations.
-/
theorem product_irreducible_classification [Finite G] [Finite H] [CharZero k] [IsAlgClosed k]
    [Module.Finite k V] (ρ : Representation k (G × H) V) [Representation.IsIrreducible ρ] :
    ∃ S : Subrepresentation (ρ.comp (MonoidHom.inl G H)),
      ∃ T : Subrepresentation (multiplicityRepresentation S.toRepresentation ρ),
        Representation.IsIrreducible S.toRepresentation ∧
          Representation.IsIrreducible T.toRepresentation ∧
            Nonempty ((externalTensor S.toRepresentation T.toRepresentation).Equiv ρ) := by
  let := irreducible_nontrivial ρ
  obtain ⟨S, hS⟩ := exists_irreducible_subrepresentation (ρ.comp (MonoidHom.inl G H))
  let := hS
  let : Nontrivial (Representation.IntertwiningMap S.toRepresentation
      (ρ.comp (MonoidHom.inl G H))) :=
    ⟨⟨subrepresentationInclusion S, 0,
      subrepresentationInclusion_ne_zero (ρ.comp (MonoidHom.inl G H)) S⟩⟩
  obtain ⟨T, hT⟩ :=
    exists_irreducible_subrepresentation (multiplicityRepresentation S.toRepresentation ρ)
  let := hT
  let j := subrepresentationInclusion T
  have hj := subrepresentationInclusion_ne_zero (multiplicityRepresentation S.toRepresentation ρ) T
  let A := productEvaluation S.toRepresentation ρ T.toRepresentation j
  have hA : A ≠ 0 := productEvaluation_ne_zero _ _ _ _ hj
  let := externalTensor_irreducible S.toRepresentation T.toRepresentation
  exact ⟨S, T, hS, hT, ⟨A.ofBijective
    ((Representation.IsIrreducible.bijective_or_eq_zero A).resolve_right hA)⟩⟩

end FiniteGeneralLinear
