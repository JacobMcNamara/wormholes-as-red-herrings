module

public import WStar.RestrictedPresentation
public import Wormholes.BUYonedaDouble
public import Wormholes.BUYonedaNorm

/-!
# Normal equivalence on the original double commutant

The Yoneda functor on original labels is an isometry for the uniform
norm on natural transformations. Its inverse supplies the hom preduals.
Both directions are normal, and evaluation on the labels detects normal
linear dagger functors into the presheaf category.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical WStar.OppositeCategory

namespace Wormholes.TracePairingData.CBU

open scoped CBUvN
universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)

namespace Overlap

set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000

attribute [local irreducible] pairing solution presentation vNPresentation embedding

open WStar.Hilbert.Representation

theorem vN_norm_forward {X Y : CBU.{max v r t} bordisms partitionFunction traceFolds} (f : X ⟶ Y) :
    ‖(vNYonedaEquivalence.{t} sectors cylinders).functor.map f‖ = ‖f‖ :=
  (solution.{t} sectors cylinders).restricted_norm_forward normal_embedding_large
    embedding_generates (detectsNorm.{max v r t} sectors cylinders) f

theorem vN_norm_inverse {F targetPresheaf : VnPresheaf.{t} bordisms partitionFunction traceFolds} (f : F ⟶ targetPresheaf) :
    ‖(vNYonedaEquivalence.{t} sectors cylinders).inverse.map f‖ = ‖f‖ :=
  (solution.{t} sectors cylinders).restricted_norm_inverse normal_embedding_large
    embedding_generates (detectsNorm.{max v r t} sectors cylinders) f

/-- The chosen preduals for uniformly bounded natural transformations. -/
abbrev vNPresheafPresentation :=
  restrictedPresentation.{_,_,_,max v r t} (solution.{t} sectors cylinders)
    normal_embedding_large embedding_generates (detectsNorm.{max v r t} sectors cylinders)

include sectors cylinders in
theorem vN_cStar : CStarCategory (VnPresheaf.{t} bordisms partitionFunction traceFolds) :=
  (solution.{t} sectors cylinders).restricted_cStar normal_embedding_large
    embedding_generates (detectsNorm.{max v r t} sectors cylinders)

theorem vN_wStar :
    let := vN_cStar.{t} sectors cylinders
    WStar.WStarCategory (VnPresheaf.{t} bordisms partitionFunction traceFolds) := by
  let := vN_cStar.{t} sectors cylinders
  exact (vNPresheafPresentation.{t} sectors cylinders).category

include sectors cylinders in
theorem vN_presheaf_complete :
    WStar.IsCauchyComplete.{max v r t} (VnPresheaf.{t} bordisms partitionFunction traceFolds) :=
  restricted_complete.{_,_,_,max v r t,max v r t} (solution.{t} sectors cylinders)
    normal_embedding_large embedding_generates isCauchyComplete

theorem vN_normal_forward :
    presentation.Normal (vNPresheafPresentation.{t} sectors cylinders)
      (vNYonedaEquivalence.{t} sectors cylinders).functor :=
  restricted_normal_forward.{_,_,_,max v r t} (solution.{t} sectors cylinders)
    normal_embedding_large embedding_generates (detectsNorm.{max v r t} sectors cylinders)

theorem vN_normal_inverse :
    (vNPresheafPresentation.{t} sectors cylinders).Normal presentation (vNYonedaEquivalence.{t} sectors
      cylinders).inverse :=
  restricted_normal_inverse.{_,_,_,max v r t} (solution.{t} sectors cylinders)
    normal_embedding_large embedding_generates (detectsNorm.{max v r t} sectors cylinders)

theorem vN_normal_evaluate (X : CBUvN bordisms partitionFunction traceFolds) :
    (vNPresheafPresentation.{t} sectors cylinders).Normal WStar.Hilbert.presentation
      (WStar.Hilbert.BoundedPresheaf.evaluate vNPresentation X) :=
  restricted_normal_evaluate.{_,_,_,max v r t} (solution.{t} sectors cylinders)
    normal_embedding_large embedding_generates (detectsNorm.{max v r t} sectors cylinders) X

/-- Pointwise criterion for normality on the presheaf side. -/
theorem vN_normal_iff_evaluate {E : Type*} [Category* E] [Preadditive E]
    [Linear ℂ E] [DaggerCategory E] [∀ X Y : E, Norm (X ⟶ Y)]
    [DaggerPreadditive E] [DaggerLinear ℂ E] [CStarCategory E]
    (targetStructure : WStar.Presentation E) (H : E ⥤ VnPresheaf.{t} bordisms partitionFunction traceFolds)
    [H.Additive] [H.Linear ℂ] [H.PreservesDagger] :
    targetStructure.Normal (vNPresheafPresentation.{t} sectors cylinders) H ↔ ∀ X,
      targetStructure.Normal WStar.Hilbert.presentation
      (H ⋙ WStar.Hilbert.BoundedPresheaf.evaluate vNPresentation X) :=
  restricted_normal_iff_evaluate.{_,_,_,max v r t} (solution.{t} sectors cylinders)
    normal_embedding_large embedding_generates (detectsNorm.{max v r t} sectors cylinders) targetStructure H

end Overlap
end Wormholes.TracePairingData.CBU
