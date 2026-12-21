module

public import Wormholes.SourceExistingCover
public import Wormholes.SourceEmbeddingCover

/-!
# The intersection and union square for open submanifolds

The pullback over the ambient manifold remains a pullback over the
union. The two pieces cover this union, giving the pushout and the
covering sieve used for descent.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory CategoryTheory.Limits TopologicalSpace Wormholes.Source

universe u v h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  (X : Spacetime.{u} smoothModel) (U V : Opens X.space)

local notation "p₁" => X.openInclusion (inf_le_left : U ⊓ V ≤ U)
local notation "p₂" => X.openInclusion (inf_le_right : U ⊓ V ≤ V)
local notation "i₁" => X.openInclusion (le_sup_left : U ≤ U ⊔ V)
local notation "i₂" => X.openInclusion (le_sup_right : V ≤ U ⊔ V)

theorem openInclusion_pullback : IsPullback p₁ p₂ i₁ i₂ := by
  have sq := X.openPart_pullback U V
  have h (s : PullbackCone i₁ i₂) : s.fst ≫ X.incl U = s.snd ≫ X.incl V :=
    congrArg (fun a => a ≫ X.incl (U ⊔ V)) s.condition
  have e : p₁ ≫ i₁ = p₂ ≫ i₂ := rfl
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk e
    (fun s => sq.lift s.fst s.snd (h s))
    (fun s => sq.lift_fst _ _ (h s))
    (fun s => sq.lift_snd _ _ (h s))
    (fun s _ hl hr => sq.hom_ext (hl.trans (sq.lift_fst _ _ (h s)).symm)
      (hr.trans (sq.lift_snd _ _ (h s)).symm)))

theorem openInclusion_injective {U V : Opens X.space} (h : U ≤ V) :
    Function.Injective (X.openInclusion h).toFun :=
  fun _ _ e => Subtype.ext (congrArg (fun z : V => z.val) e)

theorem openInclusion_joint (x : (X.openPart (U ⊔ V)).space) :
    x ∈ Set.range (i₁).toFun ∨ x ∈ Set.range (i₂).toFun := by
  rcases x.property with hu | hv
  · exact Or.inl ⟨⟨x.val,hu⟩,rfl⟩
  · exact Or.inr ⟨⟨x.val,hv⟩,rfl⟩

theorem openInclusion_cover :
    Binary.pairSieve i₁ i₂ ∈ site smoothModel (X.openPart (U ⊔ V)) :=
  embedding_cover i₁ i₂ (X.openInclusion_joint U V)

theorem openInclusion_pushout : IsPushout p₁ p₂ i₁ i₂ :=
  embedding_pushout (X.openInclusion_injective _) (X.openInclusion_injective _)
    (X.openInclusion_joint U V) (X.openInclusion_pullback U V)

end Wormholes.Spatial.Germ.Spacetime
