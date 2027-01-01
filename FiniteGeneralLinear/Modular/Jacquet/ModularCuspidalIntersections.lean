module

public import FiniteGeneralLinear.Modular.Jacquet.ModularCuspidalCells
public import FiniteGeneralLinear.FiniteGroup.Mackey.CoinductionMackeyFixed

/-!
# Cuspidal split-block exclusion in arbitrary relative positions

For an arbitrary matrix `g`, a nonzero vector of cuspidal inducing data
fixed by `P_μ ∩ g U_ν g⁻¹` forces its Bruhat table to have exactly one
nonempty cell in every row. Write `g = p w_A q`. Conjugation by `p` carries
the kernel intersection for `w_A` into the one for `g`, since `q` normalizes
`U_ν`. Acting by the inverse of `p` on the vector reduces to the proved
cuspidal row criterion for `A`.

The proof uses the existing Bruhat classification and row-parabolic
sections. No character-zero or semisimplicity hypothesis is used.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {F k : Type*} [Field F] [Field k] {n : ℕ} (μ ν : Composition n)
  {V : Fin μ.length → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- A nonzero cuspidal tensor fixed at an arbitrary parabolic-unipotent
intersection forces an unsplit row in every position of its Bruhat table. -/
theorem exists_unsplit_bruhat_table_of_cuspidal_fixed
    (π : ∀ i, Representation k (GeneralLinear (μ.blocksFun i) F) (V i))
    (hπ : ∀ i, IsCuspidal (π i)) (g : GeneralLinear n F)
    (v : PiTensorProduct k V) (hv : v ≠ 0)
    (hfix : v ∈ Representation.invariants
      (((externalTensorFamily π).comp (leviProjection μ)).comp
        (coindMackeyIntersection (parabolic (F := F) μ).subtype
          (unipotentRadical ν) g).subtype)) :
    ∃ A : ParameterMatrix μ ν,
      g ∈ DoubleCoset.doubleCoset A.representative
        (parabolic (F := F) μ) (parabolic (F := F) ν) ∧
      ∀ i, ∃! j, 0 < A i j := by
  obtain ⟨A, hA⟩ := exists_bruhat_representative μ ν g
  obtain ⟨p, hp, q, hq, hg⟩ := DoubleCoset.mem_doubleCoset.mp hA
  let p' : parabolic (F := F) μ := ⟨p, hp⟩
  let q' : parabolic (F := F) ν := ⟨q, hq⟩
  let δ := (externalTensorFamily π).comp (leviProjection μ)
  let v' := δ p'⁻¹ v
  have hv' : v' ≠ 0 := by
    intro h
    have he := congrArg (δ p') h
    have hz : v = 0 := by
      simpa only [v', ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
        map_one, Module.End.one_apply, map_zero] using he
    exact hv hz
  have hfix' : v' ∈ Representation.invariants
      (((externalTensorFamily π).comp A.rowLevi).comp A.columnLevi.ker.subtype) := by
    intro u
    let a := A.rowInclusion u.val
    let t := p' * a * p'⁻¹
    have ht : t ∈ coindMackeyIntersection (parabolic (F := F) μ).subtype
        (unipotentRadical ν) g := by
      change g⁻¹ * t.val * g ∈ unipotentRadical ν
      let r := q'⁻¹ * A.columnInclusion u.val * q'
      have hr : r ∈ (leviProjection (F := F) ν).ker := by
        change leviProjection ν (q'⁻¹ * A.columnInclusion u.val * q') = 1
        have hu : leviProjection ν (A.columnInclusion u.val) = 1 := u.property
        rw [map_mul, map_mul, map_inv, hu, mul_one, inv_mul_cancel]
      refine ⟨r, hr, ?_⟩
      change q⁻¹ * (A.representative⁻¹ * u.val.val * A.representative) * q =
        g⁻¹ * (p * u.val.val * p⁻¹) * g
      rw [hg]
      group
    have htfix : δ t v = v := hfix ⟨t, ht⟩
    change δ a (δ p'⁻¹ v) = δ p'⁻¹ v
    have he : a * p'⁻¹ = p'⁻¹ * t := by dsimp [t]; group
    calc
      δ a (δ p'⁻¹ v) = δ (a * p'⁻¹) v := by rw [map_mul, Module.End.mul_apply]
      _ = δ (p'⁻¹ * t) v := by rw [he]
      _ = δ p'⁻¹ (δ t v) := by rw [map_mul, Module.End.mul_apply]
      _ = δ p'⁻¹ v := congrArg (δ p'⁻¹) htfix
  exact ⟨A, hA, A.unique_row_cell_of_cuspidal_column_kernel_fixed π hπ v' hv' hfix'⟩

end FiniteGeneralLinear
