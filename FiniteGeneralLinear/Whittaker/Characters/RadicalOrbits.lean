module

public import FiniteGeneralLinear.Whittaker.Characters.RadicalCharacters
public import FiniteGeneralLinear.FiniteGroup.CharacterSpaces.CharacterInertia

/-!
# Orbits of radical characters

The nontrivial characters of the last-column radical form one mirabolic orbit.
The stabilizer of the last-coordinate character is the subgroup used in `Φ⁺`.

## References

- Related character orbits for the mirabolic radical: Carmon2023,
§4.1.1; Math738Lectures, Chapter
  6, §“Bernstein–Zelevinsky derivatives.”
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

/-- An invertible matrix can carry any nonzero column to any other. -/
theorem exists_mulVec_eq {x y : Fin n → F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : GeneralLinear n F, g.val.mulVec x = y := by
  let ex := LinearEquiv.toSpanNonzeroSingleton F (Fin n → F) x hx
  let ey := LinearEquiv.toSpanNonzeroSingleton F (Fin n → F) y hy
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq (ex.symm.trans ey)
  have hxy : e x = y := by
    have h := he (ex 1)
    change (ey (ex.symm (ex 1))).val = e (ex 1).val at h
    rw [ex.symm_apply_apply] at h
    simpa [ex, ey] using h.symm
  let g := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  refine ⟨g, ?_⟩
  have h := congrArg (fun z : LinearMap.GeneralLinearGroup F (Fin n → F) => z.val x)
    (Matrix.GeneralLinearGroup.toLin.apply_symm_apply
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e))
  exact h.trans hxy

/-- Any nonzero row occurs as the last row of an invertible matrix. -/
theorem exists_last_row (t : Fin (n + 1) → F) (ht : t ≠ 0) :
    ∃ g : GeneralLinear (n + 1) F, g.val (Fin.last n) = t := by
  classical
  have hz : (Pi.single (Fin.last n) (1 : F) : Fin (n + 1) → F) ≠ 0 := by
    intro h
    have := congrFun h (Fin.last n)
    simp at this
  obtain ⟨g, hg⟩ := exists_mulVec_eq hz ht
  refine ⟨generalLinearTranspose g, ?_⟩
  funext i
  have h := congrFun hg i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- Radical characters in the matrix coordinates. -/
def radicalRowCharacter (ψ : AddChar F ℂ) (t : Fin n → F) :
    Character ℂ (mirabolicQuotient (F := F) (n := n)).ker :=
  (additiveCharacter (rowCharacter ψ t)).comp radicalEquiv.symm.toMonoidHom

@[simp] theorem radicalRowCharacter_radical (ψ : AddChar F ℂ) (t x : Fin n → F) :
    (radicalRowCharacter ψ t (radicalEquiv (Multiplicative.ofAdd x)) : ℂ) =
      ψ (dotProduct t x) := by
  simp [radicalRowCharacter]

/-- The distinguished character is evaluation at the final column coordinate. -/
def radicalCharacter (ψ : AddChar F ℂ) :
    Character ℂ (mirabolicQuotient (F := F) (n := n + 1)).ker :=
  radicalRowCharacter ψ (Pi.single (Fin.last n) 1)

@[simp] theorem radicalCharacter_radical (ψ : AddChar F ℂ) (x : Fin (n + 1) → F) :
    (radicalCharacter ψ (radicalEquiv (Multiplicative.ofAdd x)) : ℂ) = ψ (x (Fin.last n)) := by
  classical
  simp [radicalCharacter, dotProduct, Pi.single_apply]

/-- Conjugation acts on radical coordinates by matrix multiplication. -/
theorem radical_conjugate (g : mirabolic (F := F) n) (x : Fin n → F) :
    MulAut.conjNormal g (radicalEquiv (Multiplicative.ofAdd x)) =
      radicalEquiv (Multiplicative.ofAdd ((mirabolicQuotient g).val.mulVec x)) := by
  apply Subtype.ext
  rw [MulAut.conjNormal_apply]
  change g * radicalEmbedding (Multiplicative.ofAdd x) * g⁻¹ = _
  rw [mirabolic_radical_commute, mul_inv_cancel_right]
  rfl

theorem radicalCharacter_ne_one (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    radicalCharacter (n := n) ψ ≠ 1 := by
  classical
  intro h
  apply hψ
  ext a
  have he := congrArg (fun χ : Character ℂ (mirabolicQuotient (F := F) (n := n + 1)).ker =>
    (χ (radicalEquiv (Multiplicative.ofAdd (Pi.single (Fin.last n) a))) : ℂ)) h
  simpa using he

/-- The concrete subgroup in the definition of `Φ⁺` is precisely the inertia subgroup. -/
theorem radicalCharacter_inertia (ψ : AddChar F ℂ) (hψ : ψ ≠ 0) :
    characterInertia (mirabolicQuotient (F := F) (n := n + 1)).ker (radicalCharacter ψ) =
      mirabolicInertia n := by
  classical
  ext g
  constructor
  · intro hg
    change (mirabolicQuotient g).val (Fin.last n) =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n)
    funext i
    apply addChar_scalar_injective ψ hψ
    intro a
    have he := congrArg Units.val (hg (radicalEquiv (Multiplicative.ofAdd (Pi.single i a))))
    rw [radical_conjugate, radicalCharacter_radical, radicalCharacter_radical] at he
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using he
  · intro hg h
    obtain ⟨x, rfl⟩ := radicalEquiv.surjective h
    apply Units.ext
    change (radicalCharacter ψ (MulAut.conjNormal g
      (radicalEquiv (Multiplicative.ofAdd x.toAdd))) : ℂ) =
        (radicalCharacter ψ (radicalEquiv (Multiplicative.ofAdd x.toAdd)) : ℂ)
    rw [radical_conjugate, radicalCharacter_radical, radicalCharacter_radical]
    have he : (mirabolicQuotient g).val (Fin.last n) =
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) := hg
    congr 1
    simp only [Matrix.mulVec, dotProduct, he]
    exact congrFun (Matrix.one_mulVec x.toAdd) (Fin.last n)

end FiniteGeneralLinear.Whittaker

namespace FiniteGeneralLinear.Whittaker

variable {F : Type*} [Field F] {n : ℕ}

instance radical_isMulCommutative :
    IsMulCommutative (mirabolicQuotient (F := F) (n := n)).ker :=
  IsMulCommutative.of_comm (fun x y => radicalEquiv.symm.injective (by
    simp only [map_mul]
    exact mul_comm _ _))

/-- Conjugating the distinguished character reads the last row of the quotient matrix. -/
theorem radicalCharacter_conjugate (ψ : AddChar F ℂ)
    (g : mirabolic (F := F) (n + 1)) :
    (radicalCharacter ψ).comp (MulAut.conjNormal g).toMonoidHom =
      radicalRowCharacter ψ ((mirabolicQuotient g).val (Fin.last n)) := by
  apply DFunLike.ext
  intro u
  obtain ⟨x, rfl⟩ := radicalEquiv.surjective u
  apply Units.ext
  change (radicalCharacter ψ (MulAut.conjNormal g
    (radicalEquiv (Multiplicative.ofAdd x.toAdd))) : ℂ) = _
  rw [radical_conjugate, radicalCharacter_radical]
  exact (radicalRowCharacter_radical ψ _ x.toAdd).symm

/-- The nontrivial radical characters form one orbit under the mirabolic group. -/
theorem radicalCharacter_orbit [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 0)
    (ω : Character ℂ (mirabolicQuotient (F := F) (n := n + 1)).ker) (hω : ω ≠ 1) :
    ∃ g : mirabolic (F := F) (n + 1),
      ω = (radicalCharacter ψ).comp (MulAut.conjNormal g).toMonoidHom := by
  let α : AddChar (Fin (n + 1) → F) ℂ := AddChar.toMonoidHomEquiv.symm
    ((Units.coeHom ℂ).comp (ω.comp radicalEquiv.toMonoidHom))
  obtain ⟨t, ht⟩ := (rowCharacterEquiv ψ hψ).surjective α
  have he : ω = radicalRowCharacter ψ t := by
    apply DFunLike.ext
    intro u
    obtain ⟨x, rfl⟩ := radicalEquiv.surjective u
    apply Units.ext
    have hh := DFunLike.congr_fun ht x.toAdd
    exact hh.symm.trans (radicalRowCharacter_radical ψ t x.toAdd).symm
  have hn : t ≠ 0 := by
    intro hz
    apply hω
    rw [he, hz]
    apply DFunLike.ext
    intro u
    obtain ⟨x, rfl⟩ := radicalEquiv.surjective u
    apply Units.ext
    change (radicalRowCharacter ψ 0 (radicalEquiv (Multiplicative.ofAdd x.toAdd)) : ℂ) = 1
    rw [radicalRowCharacter_radical]
    simp
  obtain ⟨g, hg⟩ := exists_last_row t hn
  refine ⟨mirabolicSection g, ?_⟩
  rw [radicalCharacter_conjugate, mirabolicQuotient_section, hg]
  exact he

end FiniteGeneralLinear.Whittaker
