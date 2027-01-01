module

public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Product coordinates for a split group quotient
-/

@[expose] public section

namespace FiniteGeneralLinear

variable {G H : Type*} [Group G] [Group H]

/-- Any set-theoretic section of a quotient supplies product coordinates
on its underlying set. -/
def splitKernelEquiv (p : G →* H) (s : H → G) (hs : ∀ h, p (s h) = h) :
    H × p.ker ≃ G where
  toFun z := s z.1 * z.2.val
  invFun g := ⟨p g, ⟨(s (p g))⁻¹ * g, by change p _ = 1; simp [hs]⟩⟩
  left_inv z := by
    rcases z with ⟨h, u⟩
    have hu : p u.val = 1 := u.property
    apply Prod.ext
    · simp [hs, hu]
    · apply Subtype.ext; simp [hs, hu]
  right_inv g := by simp

end FiniteGeneralLinear
