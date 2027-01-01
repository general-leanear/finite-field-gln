module

public import FiniteGeneralLinear.Modular.CuspidalData.ModularCuspidalData
public import FiniteGeneralLinear.FiniteGroup.Mackey.Mackey

/-!
# Empty cuspidal data

The degree-zero general linear group is trivial. Its irreducible
representations occur in the induction of the empty cuspidal family, over
any coefficient field. The proof uses the inducing delta function and does
not assume that representations are semisimple.
-/

@[expose] public section

noncomputable section
namespace FiniteGeneralLinear.ModularCuspidalData
open scoped TensorProduct

variable {F k : Type*} [Field F] [Field k]

/-- The empty cuspidal family in degree zero. -/
def empty : ModularCuspidalData F k 0 where
  blocks := BlockDecomposition.ofComposition (Composition.ones 0)
  positive i := Fin.elim0 i
  factors i := Fin.elim0 i
  cuspidal i := Fin.elim0 i

/-- Empty inducing data have an empty multiset of cuspidal labels. -/
theorem empty_classes : (empty (F := F) (k := k)).classes = 0 := by
  change familyMultiset (fun i : Fin 0 => Fin.elim0 i) = 0
  simp [familyMultiset]

/-- Every degree-zero irreducible embeds in the induction of the empty
cuspidal family. -/
theorem empty_embeds {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k (GeneralLinear 0 F) V) [Representation.IsIrreducible ρ] :
    (empty (F := F) (k := k)).Embeds ρ := by
  classical
  let D := (empty (F := F) (k := k)).blocks
  let τ := (externalTensorFamily (empty (F := F) (k := k)).factor).comp D.projection
  let e2 : (⨂[k] i : Fin 0, ((empty (F := F) (k := k)).factors i).representative) ≃ₗ[k] k :=
    PiTensorProduct.isEmptyEquiv (Fin 0)
  let ev0 : (empty (F := F) (k := k)).Space →ₗ[k]
      (⨂[k] i : Fin 0, ((empty (F := F) (k := k)).factors i).representative) :=
    { toFun := fun f => f.val 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ev : (empty (F := F) (k := k)).Space →ₗ[k] k := e2.toLinearMap.comp ev0
  let t := inductionDelta τ (PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i))
  have ht : ev t = 1 := by
    change e2
      ((inductionDelta τ (PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i))).val 1) = 1
    have hd := inductionDelta_apply_mem τ (PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i)) 1
    change (inductionDelta τ (PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i))).val 1 =
      _ at hd
    rw [hd, map_one, Module.End.one_apply]
    exact PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) _
  let : Nontrivial V := irreducible_nontrivial ρ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let A : (empty (F := F) (k := k)).induced.IntertwiningMap ρ :=
    ⟨(LinearMap.toSpanSingleton k V v).comp ev, by
      intro g
      have hg : g = 1 := Subsingleton.elim g 1
      rw [hg]
      simp only [map_one, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]⟩
  have hA : A ≠ 0 := by
    intro h
    have hv' := congrArg (fun f : (empty (F := F) (k := k)).induced.IntertwiningMap ρ =>
      f t) h
    have hvz : v = 0 := by simpa [A, ht] using hv'
    exact hv hvz
  have hev : Function.Injective ev := by
    intro x y hxy
    apply Subtype.ext
    funext g
    have hg : g = 1 := Subsingleton.elim g 1
    subst g
    apply e2.injective
    exact hxy
  have hAi : Function.Injective A := by
    intro x y hxy
    apply hev
    apply smul_left_injective k hv
    exact hxy
  let e := A.ofBijective ⟨hAi,
    (Representation.IsIrreducible.surjective_or_eq_zero A).resolve_right hA⟩
  exact IsSubrepresentation.of_equiv e.symm

/-- Every degree-zero irreducible is a subquotient of the induction of the
empty family. -/
theorem empty_supports {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k (GeneralLinear 0 F) V) [Representation.IsIrreducible ρ] :
    (empty (F := F) (k := k)).Supports ρ :=
  (empty_embeds ρ).supports _

/-- A zero-dimensional block contributes no cuspidal labels, even when
its size is only propositionally equal to zero. -/
theorem exists_empty_embedding {n : ℕ} (hn : n = 0) {V : Type*}
    [AddCommGroup V] [Module k V]
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ] :
    ∃ D : ModularCuspidalData F k n, D.Embeds ρ ∧ D.classes = 0 := by
  subst n
  exact ⟨empty, empty_embeds ρ, empty_classes⟩

/-- A cuspidal irreducible has either its singleton positive-degree
cuspidal datum or the empty degree-zero datum. This formulation retains
the actual labels and includes the trivial general-linear group. -/
theorem exists_embedding_of_isCuspidal_or_zero {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ : Representation k (GeneralLinear n F) V) [Representation.IsIrreducible ρ]
    (hρ : IsCuspidal ρ) : ∃ D : ModularCuspidalData F k n, D.Embeds ρ ∧
      ∀ c ∈ D.classes, c = ⟨n, IrreducibleRepresentationClass.ofRepresentation ρ⟩ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨empty, empty_embeds ρ, ?_⟩
    simp [empty_classes]
  · obtain ⟨D, he, hc⟩ := exists_embedding_of_isCuspidal hn ρ hρ
    refine ⟨D, he, ?_⟩
    intro c h
    simpa only [hc, Multiset.mem_singleton] using h

end FiniteGeneralLinear.ModularCuspidalData
