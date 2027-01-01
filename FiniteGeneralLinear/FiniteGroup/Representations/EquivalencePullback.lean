module

public import FiniteGeneralLinear.FiniteGroup.Induction.Induction

/-!
# Pullback and induction of representation equivalences

A representation equivalence pulls back along any monoid homomorphism,
without changing its underlying linear equivalence. This construction
only needs a coefficient semiring. Inducing an equivalence acts pointwise
on equivariant functions. The evaluation lemmas make these descriptions
available without unfolding a concrete coefficient equivalence.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

section Pullback

variable {k G H V W : Type*} [Semiring k] [Monoid G] [Monoid H]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- Pull back a representation equivalence along a monoid homomorphism. -/
def representationCompEquiv (φ : H →* G)
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) :
    Representation.Equiv (ρ.comp φ) (σ.comp φ) :=
  Representation.Equiv.mk e.toLinearEquiv (fun h => e.isIntertwining' (φ h))

/-- Pulling back an equivalence preserves its value on every vector. -/
@[simp] theorem representationCompEquiv_apply (φ : H →* G)
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) (v : V) :
    representationCompEquiv φ e v = e v := rfl

end Pullback

section Induced

variable {k H G V W : Type*} [Semiring k] [Monoid H] [Monoid G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- An equivalence of coefficient representations induces an equivalence
of coinduced representations. The construction is pointwise and requires
only the semiring and monoid hypotheses of `Representation.coind`. -/
def coindEquiv (φ : H →* G)
    {ρ : Representation k H V} {σ : Representation k H W} (e : ρ.Equiv σ) :
    (Representation.coind φ ρ).Equiv (Representation.coind φ σ) where
  __ := Representation.coindMap φ e.toIntertwiningMap
  invFun := Representation.coindMap φ e.symm.toIntertwiningMap
  left_inv f := by
    apply Subtype.ext
    funext g
    exact e.symm_apply_apply _
  right_inv f := by
    apply Subtype.ext
    funext g
    exact e.apply_symm_apply _

/-- Inducing an equivalence applies it to the value of an equivariant
function at each ambient group element. -/
@[simp] theorem coindEquiv_apply (φ : H →* G)
    {ρ : Representation k H V} {σ : Representation k H W} (e : ρ.Equiv σ)
    (f : Representation.coindV φ ρ) (g : G) :
    (coindEquiv φ e f).val g = e (f.val g) := rfl

end Induced

end FiniteGeneralLinear
