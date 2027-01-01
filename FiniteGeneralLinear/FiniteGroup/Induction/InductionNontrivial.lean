module

public import FiniteGeneralLinear.FiniteGroup.Mackey.Mackey

/-! # Nontriviality of induction from a subgroup

## References

- Related induced-representation construction: Carmon2023, §2.1,
Theorem 2.5; §3.1, Propositions
  3.2–3.4.
-/

@[expose] public section

noncomputable section

namespace FiniteGeneralLinear

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {H : Subgroup G} (ρ : Representation k H V)

theorem inductionDelta_injective : Function.Injective (inductionDelta ρ) := by
  intro v w he
  have hh := congrArg (fun f : InducedSpace H ρ => f.val 1) he
  simpa only [show (1 : G) = ((1 : H) : G) from rfl,
    inductionDelta_apply_mem, map_one, Module.End.one_apply] using hh

theorem inducedSpace_nontrivial [Nontrivial V] : Nontrivial (InducedSpace H ρ) := by
  obtain ⟨v, w, hne⟩ := exists_pair_ne V
  exact ⟨⟨inductionDelta ρ v, inductionDelta ρ w, fun he => hne (inductionDelta_injective ρ he)⟩⟩

end FiniteGeneralLinear
