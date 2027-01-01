module

public import FiniteGeneralLinear.FiniteGroup.Jacquet.JacquetAdjunction
public import FiniteGeneralLinear.FiniteGroup.TensorFamilies.TensorFamilyIrreducibles

/-!
# Characters of Jacquet representations

The character on the fixed subspace is computed by averaging the ambient
character over the kernel. This also gives tensor factorization for products.

## References

- Related Jacquet character formula: Carmon2023, Theorem 3.15
(parabolic Mackey formula).
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

open scoped BigOperators TensorProduct

variable {k P L V : Type*} [Field k] [CharZero k] [Group P] [Group L]
  [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Trace on the fixed subspace equals the trace of the ambient action after averaging. -/
theorem splitJacquet_character_trace (φ : P →* L) (s : L →* P) [Fintype φ.ker]
    (ρ : Representation k P V) (l : L) :
    Representation.character (splitJacquet φ s ρ) l =
      LinearMap.trace k V ((ρ (s l)).comp (averagingProjection (ρ.comp φ.ker.subtype))) := by
  let J := Representation.invariants (ρ.comp φ.ker.subtype)
  have h : splitJacquet φ s ρ l =
      (averagingToInvariants ρ φ.ker).comp ((ρ (s l)).comp J.subtype) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (splitJacquet φ s ρ l v : V) =
      averagingProjection (ρ.comp φ.ker.subtype) (splitJacquet φ s ρ l v : V)
    exact (averagingProjection_of_invariant _ (splitJacquet φ s ρ l v).property).symm
  rw [Representation.character, h, LinearMap.trace_comp_comm']
  rfl

/-- The character formula for a Jacquet representation of a split quotient. -/
theorem splitJacquet_character (φ : P →* L) (s : L →* P) [Fintype φ.ker]
    (ρ : Representation k P V) (l : L) :
    Representation.character (splitJacquet φ s ρ) l =
      (Fintype.card φ.ker : k)⁻¹ * ∑ u : φ.ker, ρ.character (s l * u.val) := by
  rw [splitJacquet_character_trace]
  simp only [averagingProjection, sumAction, LinearMap.comp_smul,
    map_smul, smul_eq_mul, Representation.character, MonoidHom.comp_apply,
    Subgroup.subtype_apply, map_mul]
  rw [← Module.End.mul_eq_comp, Finset.mul_sum, map_sum]

/-- The kernel of a product of homomorphisms is the product of the kernels. -/
def piMapKerEquiv {ι : Type*} {P L : ι → Type*} [∀ i, Group (P i)] [∀ i, Group (L i)]
    (φ : ∀ i, P i →* L i) : (MonoidHom.piMap φ).ker ≃* (∀ i, (φ i).ker) where
  toFun u i := ⟨u.val i, congrFun u.property i⟩
  invFun u := ⟨fun i => (u i).val, funext (fun i => (u i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Jacquet characters factor over finite products of groups. -/
theorem splitJacquet_tensorFamily_character {ι : Type*} [Fintype ι]
    {P L V : ι → Type*} [∀ i, Group (P i)] [∀ i, Group (L i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
    (φ : ∀ i, P i →* L i) (s : ∀ i, L i →* P i) [∀ i, Finite (φ i).ker]
    (ρ : ∀ i, Representation k (P i) (V i)) (l : ∀ i, L i) :
    Representation.character
        (splitJacquet (MonoidHom.piMap φ) (MonoidHom.piMap s) (externalTensorFamily ρ)) l =
      ∏ i, Representation.character (splitJacquet (φ i) (s i) (ρ i)) (l i) := by
  classical
  let := fun i => Fintype.ofFinite (φ i).ker
  let e := piMapKerEquiv φ
  let : Fintype (MonoidHom.piMap φ).ker := Fintype.ofEquiv _ e.symm.toEquiv
  have hcard : Fintype.card (MonoidHom.piMap φ).ker = ∏ i, Fintype.card (φ i).ker := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_pi]
  have hsum : (∑ u : (MonoidHom.piMap φ).ker,
      (externalTensorFamily ρ).character (MonoidHom.piMap s l * u.val)) =
        ∏ i, ∑ u : (φ i).ker, (ρ i).character (s i (l i) * u.val) := by
    rw [← Equiv.sum_comp e.symm.toEquiv]
    simp only [externalTensorFamily_character]
    change (∑ u : ∀ i, (φ i).ker, ∏ i, (ρ i).character (s i (l i) * (u i).val)) = _
    exact (Fintype.prod_sum (fun i (u : (φ i).ker) =>
      (ρ i).character (s i (l i) * u.val))).symm
  rw [splitJacquet_character, hsum, hcard, Nat.cast_prod, ← Finset.prod_inv_distrib]
  simp only [splitJacquet_character, Finset.prod_mul_distrib]

/-- Jacquet restriction commutes with external tensor products, as an actual
equivalence of representations of the product Levi group. -/
def splitJacquetTensorFamilyEquiv {ι : Type*} [Fintype ι]
    {P L V : ι → Type*} [∀ i, Group (P i)] [∀ i, Group (L i)] [∀ i, Finite (L i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
    (φ : ∀ i, P i →* L i) (s : ∀ i, L i →* P i) [∀ i, Finite (φ i).ker]
    (ρ : ∀ i, Representation k (P i) (V i)) :
    Representation.Equiv
      (splitJacquet (MonoidHom.piMap φ) (MonoidHom.piMap s) (externalTensorFamily ρ))
      (externalTensorFamily (fun i => splitJacquet (φ i) (s i) (ρ i))) :=
  Classical.choice ((representation_equiv_iff_character_eq _ _).mpr (by
    funext l
    rw [splitJacquet_tensorFamily_character, externalTensorFamily_character]))

/-- The multiplicity of a family of irreducibles in a product Jacquet space
is the product of the individual Jacquet multiplicities.
-/
theorem multiplicity_splitJacquet_tensorFamily [IsAlgClosed k] {r : ℕ}
    {P L V : Fin r → Type*} [∀ i, Group (P i)] [∀ i, Group (L i)] [∀ i, Finite (L i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Module.Finite k (V i)]
    (φ : ∀ i, P i →* L i) (s : ∀ i, L i →* P i) [∀ i, Finite (φ i).ker]
    (ρ : ∀ i, Representation k (P i) (V i)) (χ : ∀ i, IrreducibleCharacter k (L i)) :
    multiplicity (IrreducibleCharacter.tensorFamily χ)
        (splitJacquet (MonoidHom.piMap φ) (MonoidHom.piMap s) (externalTensorFamily ρ)) =
      ∏ i, multiplicity (χ i) (splitJacquet (φ i) (s i) (ρ i)) := by
  have h := finrank_intertwining_character_congr_right
    (IrreducibleCharacter.tensorFamily χ).representation _ _
    (Representation.char_iso (splitJacquetTensorFamilyEquiv φ s ρ))
  exact h.trans (multiplicity_tensorFamily χ _)

end FiniteGeneralLinear
