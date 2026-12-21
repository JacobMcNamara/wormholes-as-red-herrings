module

public import WStar.Completion
public import WStar.SumBound
public import WStar.OppositeCategory

/-!
# Automatic boundedness of natural transformations

If every countable family embeds isometrically into one object, a
transformation of dagger functors has uniformly bounded components.
Each component is a compression of the one at the common object.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped WStar.HomNorm WStar.OppositeCategory

namespace WStar

universe w

variable {C D : Type*} [Category* C] [Category* D]
  [DaggerCategory C] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  [DaggerPreadditive D] [DaggerLinear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
  {F targetFunctor : C ⥤ D} [F.PreservesDagger] [targetFunctor.PreservesDagger] (τ : F ⟶ targetFunctor)

theorem norm_app_le_of_isometry {X Y : C} (f : X ⟶ Y) (h : f ≫ dagger f = 𝟙 X) :
    ‖τ.app X‖ ≤ ‖τ.app Y‖ := by
  have norm_le (H : C ⥤ D) [H.PreservesDagger] : ‖H.map f‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [← CStarCategory.norm_self_comp_dagger, ← H.map_dagger, ← H.map_comp,
      h, H.map_id, one_pow]
    exact CStarCategory.norm_id_le_one _
  have e : τ.app X = F.map f ≫ τ.app Y ≫ dagger (targetFunctor.map f) := by
    rw [← Category.assoc, τ.naturality, Category.assoc, ← targetFunctor.map_dagger, ← targetFunctor.map_comp,
      h, targetFunctor.map_id, Category.comp_id]
  rw [e]
  exact IsOrthogonalSum.norm_sandwich_le (norm_le F)
    ((CStarCategory.norm_dagger _).trans_le (norm_le targetFunctor)) _

theorem bounded_natTrans
    (h : ∀ X : ℕ → C, ∃ Y : C, ∀ n, ∃ f : X n ⟶ Y, f ≫ dagger f = 𝟙 (X n)) :
    ∃ M : ℝ, ∀ X, ‖τ.app X‖ ≤ M := by
  by_contra! hn
  choose X hX using fun n : ℕ => hn n
  obtain ⟨Y,hY⟩ := h X
  obtain ⟨n,hn⟩ := exists_nat_gt ‖τ.app Y‖
  obtain ⟨f,hf⟩ := hY n
  exact (not_lt_of_ge (norm_app_le_of_isometry τ f hf)) (hn.trans (hX n))

theorem IsCauchyComplete.bounded_contravariant [Preadditive C]
    (h : IsCauchyComplete.{w} C) {F targetFunctor : Cᵒᵖ ⥤ D} [F.PreservesDagger] [targetFunctor.PreservesDagger]
    (t : F ⟶ targetFunctor) : ∃ M : ℝ, ∀ X, ‖t.app X‖ ≤ M := by
  apply bounded_natTrans t
  intro X
  obtain ⟨Y,u,hu⟩ := h.sums (ULift.{w} ℕ) (fun n => (X n.down).unop)
  refine ⟨Opposite.op Y, fun n => ⟨(dagger (u ⟨n⟩)).op, ?_⟩⟩
  apply Quiver.Hom.unop_inj
  change dagger (dagger (u ⟨n⟩)) ≫ dagger (u ⟨n⟩) = _
  rw [dagger_dagger, hu.isometry]
  rfl

end WStar
