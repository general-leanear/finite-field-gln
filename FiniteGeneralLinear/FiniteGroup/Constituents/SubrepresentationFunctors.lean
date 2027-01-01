module

public import FiniteGeneralLinear.FiniteGroup.Constituents.Constituents
public import FiniteGeneralLinear.FiniteGroup.Induction.Induction
public import FiniteGeneralLinear.FiniteGroup.TensorProducts.TensorProduct

/-!
# Embeddings under restriction, induction, and tensor products

## References

- Related subrepresentation and induction functors: Carmon2023,
§2.1, Theorems 2.5–2.7; Theorem
  3.15.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G H V W : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

/-- An equivalence is, in particular, an embedding. -/
theorem IsSubrepresentation.of_equiv (e : ρ.Equiv σ) : IsSubrepresentation ρ σ :=
  ⟨e.toIntertwiningMap, e.injective⟩

/-- Restriction preserves equivariant embeddings. -/
theorem IsSubrepresentation.comp (h : IsSubrepresentation ρ σ) (φ : H →* G) :
    IsSubrepresentation (ρ.comp φ) (σ.comp φ) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨⟨A.toLinearMap, fun g => A.isIntertwining' (φ g)⟩, hA⟩

/-- Coinduction preserves injectivity by applying the embedding pointwise. -/
theorem IsSubrepresentation.coind (h : IsSubrepresentation ρ σ) (φ : G →* H) :
    IsSubrepresentation (Representation.coind φ ρ) (Representation.coind φ σ) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨Representation.coindMap φ A, fun f g hfg => ?_⟩
  apply Subtype.ext
  funext x
  apply hA
  exact congrArg (fun t : Representation.coindV φ σ => t.val x) hfg

/-- Tensoring a family of intertwiners gives an intertwiner of external tensor products. -/
def externalTensorFamilyMap {I : Type*} {G V W : I → Type*}
    [∀ i, Group (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k (G i) (V i)} {σ : ∀ i, Representation k (G i) (W i)}
    (A : ∀ i, (ρ i).IntertwiningMap (σ i)) :
    (externalTensorFamily ρ).IntertwiningMap (externalTensorFamily σ) where
  toLinearMap := PiTensorProduct.map (fun i => (A i).toLinearMap)
  isIntertwining' g := by
    change (PiTensorProduct.map (fun i => (A i).toLinearMap)).comp
      (PiTensorProduct.map (fun i => ρ i (g i))) =
      (PiTensorProduct.map (fun i => σ i (g i))).comp
        (PiTensorProduct.map (fun i => (A i).toLinearMap))
    rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    congr 1
    funext i
    exact (A i).isIntertwining' (g i)

/-- External tensor products preserve a family of embeddings over a field. -/
theorem IsSubrepresentation.externalTensorFamily {I : Type*} {G V W : I → Type*}
    [∀ i, Group (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k (G i) (V i)} {σ : ∀ i, Representation k (G i) (W i)}
    (h : ∀ i, IsSubrepresentation (ρ i) (σ i)) :
    IsSubrepresentation (externalTensorFamily ρ) (externalTensorFamily σ) := by
  choose A hA using h
  choose B hB using fun i => (A i).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hA i))
  refine ⟨externalTensorFamilyMap A, ?_⟩
  have hcomp : (PiTensorProduct.map B).comp (PiTensorProduct.map (fun i => (A i).toLinearMap)) =
      LinearMap.id := by
    rw [← PiTensorProduct.map_comp]
    simp only [hB, PiTensorProduct.map_id]
  intro v w hvw
  have h := congrArg (PiTensorProduct.map B) hvw
  exact (congrArg (fun f => f v) hcomp).symm.trans
    (h.trans (congrArg (fun f => f w) hcomp))

end FiniteGeneralLinear
