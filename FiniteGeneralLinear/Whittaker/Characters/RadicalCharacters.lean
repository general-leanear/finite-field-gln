module

public import FiniteGeneralLinear.Whittaker.Derivatives.MirabolicStructure
public import FiniteGeneralLinear.FiniteGroup.Fourier.AbelianFourier
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Characters of the last-column radical

## References

- Carmon2023, §4.1.1 (extension of characters of unipotent
radicals); Math738Lectures, Chapter 6,
  §“Bernstein–Zelevinsky derivatives.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

/-- The character of columns defined by pairing with a row. -/
def rowCharacter (ψ : AddChar F ℂ) (t : Fin n → F) : AddChar (Fin n → F) ℂ :=
  ψ.compAddMonoidHom {
    toFun := fun x => dotProduct t x
    map_zero' := by simp
    map_add' := by intro x y; exact dotProduct_add _ _ _ }

@[simp] theorem rowCharacter_apply (ψ : AddChar F ℂ) (t x : Fin n → F) :
    rowCharacter ψ t x = ψ (dotProduct t x) := rfl

@[simp] theorem rowCharacter_zero (ψ : AddChar F ℂ) : rowCharacter (n := n) ψ 0 = 0 := by
  ext x
  simp

theorem rowCharacter_injective (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    Function.Injective (rowCharacter (n := n) ψ) := by
  classical
  intro t s h
  funext i
  apply addChar_scalar_injective ψ hψ
  intro a
  have he := DFunLike.congr_fun h (Pi.single i a)
  simpa [rowCharacter_apply, dotProduct, Pi.single_apply] using he

/-- Every character of the radical is given by a unique row. -/
def rowCharacterEquiv [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    (Fin n → F) ≃ AddChar (Fin n → F) ℂ := by
  classical
  let := Fintype.ofFinite F
  exact Equiv.ofBijective (rowCharacter ψ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨rowCharacter_injective ψ hψ, AddChar.card_eq.symm⟩)

/-- The radical element commutes past a mirabolic matrix by its quotient action. -/
theorem mirabolic_radical_commute (g : mirabolic (F := F) n) (x : Fin n → F) :
    g * radicalEmbedding (Multiplicative.ofAdd x) =
      radicalEmbedding (Multiplicative.ofAdd ((mirabolicQuotient g).val.mulVec x)) * g := by
  apply Subtype.ext; apply Units.ext
  change g.val.val * affineMatrix 1 x = affineMatrix 1 _ * g.val.val
  rw [mirabolic_matrix g, affineMatrix_mul, affineMatrix_mul]
  simp only [mul_one, one_mul, Matrix.one_mulVec]
  congr 1
  exact add_comm _ _

theorem mirabolic_column_mul (g h : mirabolic (F := F) n) (i : Fin n) :
    (g * h).val.val i.castSucc (Fin.last n) =
      (mirabolicQuotient g).val.mulVec (fun j => h.val.val j.castSucc (Fin.last n)) i +
        g.val.val i.castSucc (Fin.last n) := by
  change (g.val.val * h.val.val) i.castSucc (Fin.last n) = _
  rw [mirabolic_matrix g, mirabolic_matrix h, affineMatrix_mul, affineMatrix_column]
  simp only [affineMatrix_column]
  rfl

/-- The inertia subgroup of the last-coordinate character, in block coordinates. -/
def mirabolicInertia (n : ℕ) : Subgroup (mirabolic (F := F) (n + 1)) :=
  (mirabolic n).comap mirabolicQuotient

/-- Its split quotient onto the mirabolic group of one smaller degree. -/
def inertiaQuotient : mirabolicInertia (F := F) n →* mirabolic (F := F) n :=
  (mirabolicQuotient.comp (mirabolicInertia n).subtype).codRestrict _ (fun g => g.property)

/-- Embed the smaller mirabolic group as a section of the radical-character inertia quotient. -/
def inertiaSection : mirabolic (F := F) n →* mirabolicInertia (F := F) n :=
  (mirabolicSection.comp (mirabolic n).subtype).codRestrict _ (fun g => by
    change mirabolicQuotient (mirabolicSection g.val) ∈ mirabolic n
    rw [mirabolicQuotient_section]
    exact g.property)

@[simp] theorem inertiaQuotient_section (g : mirabolic (F := F) n) :
    inertiaQuotient (inertiaSection g) = g := by
  apply Subtype.ext
  exact mirabolicQuotient_section _

/-- On the inertia subgroup the final superdiagonal entry is additive. -/
def inertiaLastEntry : mirabolicInertia (F := F) n →* Multiplicative F where
  toFun g := Multiplicative.ofAdd (g.val.val.val (Fin.last n).castSucc (Fin.last (n + 1)))
  map_one' := by simp
  map_mul' g h := by
    change (g.val * h.val).val.val (Fin.last n).castSucc (Fin.last (n + 1)) = _
    rw [mirabolic_column_mul]
    have hg : (mirabolicQuotient g.val).val (Fin.last n) =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) := g.property
    simp only [Matrix.mulVec, dotProduct, hg]
    change (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F).mulVec
      (fun j => h.val.val.val j.castSucc (Fin.last (n + 1))) (Fin.last n) + _ = _
    rw [Matrix.one_mulVec]
    exact add_comm _ _

/-- Extend the radical character trivially across the smaller mirabolic group. -/
def inertiaCharacter (ψ : AddChar F ℂ) : Character ℂ (mirabolicInertia (F := F) n) :=
  (ψ.toMonoidHom.comp inertiaLastEntry).toHomUnits

@[simp] theorem inertiaCharacter_apply (ψ : AddChar F ℂ) (g : mirabolicInertia (F := F) n) :
    (inertiaCharacter ψ g : ℂ) =
      ψ (g.val.val.val (Fin.last n).castSucc (Fin.last (n + 1))) := rfl

@[simp] theorem inertiaCharacter_section (ψ : AddChar F ℂ) (g : mirabolic (F := F) n) :
    inertiaCharacter ψ (inertiaSection g) = 1 := by
  apply Units.ext
  change ψ (affineMatrix g.val.val 0 (Fin.last n).castSucc (Fin.last (n + 1))) = 1
  simp

end FiniteGeneralLinear.Whittaker
