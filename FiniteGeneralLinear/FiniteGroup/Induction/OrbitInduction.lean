module

public import FiniteGeneralLinear.FiniteGroup.Induction.Induction
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Functions on a transitive orbit as an induced representation
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G X : Type*} [Field k] [Group G] [MulAction G X]

/-- Pullback along the inverse action gives the representation on all scalar functions. -/
def functionRepresentation : Representation k G (X → k) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ • x)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_smul]

/-- Evaluate a function on the orbit of a point. The image satisfies induction covariance. -/
def orbitToInduced (x₀ : X) : (X → k) →ₗ[k]
    InducedSpace (MulAction.stabilizer G x₀)
      (Representation.trivial k (MulAction.stabilizer G x₀) k) where
  toFun f := ⟨fun g => f (g⁻¹ • x₀), by
    intro h g
    change f ((h.val * g)⁻¹ • x₀) = f (g⁻¹ • x₀)
    have hh : (h.val)⁻¹ • x₀ = x₀ := (h⁻¹).property
    rw [mul_inv_rev, mul_smul, hh]⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- The orbit evaluation map is bijective for a transitive action.

Reference: Related orbit-stabilizer induction: Carmon2023, §2.1,
Theorems 2.6–2.7 (Mackey theory).
-/
theorem orbitToInduced_bijective (x₀ : X) (ht : ∀ x, ∃ g : G, g • x₀ = x) :
    Function.Bijective (orbitToInduced (k := k) (G := G) x₀) := by
  have ht' (x : X) : ∃ g : G, g⁻¹ • x₀ = x := by
    obtain ⟨g, hg⟩ := ht x
    exact ⟨g⁻¹, by simpa using hg⟩
  choose r hr using ht'
  constructor
  · intro f f' he
    funext x
    have h := congrArg (fun z : InducedSpace (MulAction.stabilizer G x₀)
      (Representation.trivial k (MulAction.stabilizer G x₀) k) => z.val (r x)) he
    change f ((r x)⁻¹ • x₀) = f' ((r x)⁻¹ • x₀) at h
    simpa only [hr] using h
  · intro f
    refine ⟨fun x => f.val (r x), ?_⟩
    apply Subtype.ext
    funext g
    change f.val (r (g⁻¹ • x₀)) = f.val g
    let h : MulAction.stabilizer G x₀ := ⟨r (g⁻¹ • x₀) * g⁻¹, by
      change (r (g⁻¹ • x₀) * g⁻¹) • x₀ = x₀
      rw [mul_smul]
      calc
        r (g⁻¹ • x₀) • (g⁻¹ • x₀) =
            r (g⁻¹ • x₀) • ((r (g⁻¹ • x₀))⁻¹ • x₀) :=
          congrArg (fun x => r (g⁻¹ • x₀) • x) (hr (g⁻¹ • x₀)).symm
        _ = x₀ := smul_inv_smul _ _⟩
    have he := f.property h g
    simpa [h, Representation.trivial] using he

/-- Functions on a transitive set are induced from its point stabilizer. -/
def orbitInductionEquiv (x₀ : X) (ht : ∀ x, ∃ g : G, g • x₀ = x) :
    (functionRepresentation (k := k) (G := G) (X := X)).Equiv
      (induced (MulAction.stabilizer G x₀)
        (Representation.trivial k (MulAction.stabilizer G x₀) k)) where
  toLinearEquiv := LinearEquiv.ofBijective (orbitToInduced (G := G) x₀)
    (orbitToInduced_bijective x₀ ht)
  isIntertwining' g := by
    ext f x
    change f (g⁻¹ • x⁻¹ • x₀) = f ((x * g)⁻¹ • x₀)
    simp [mul_smul]

end FiniteGeneralLinear
