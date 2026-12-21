module

public import WStar.RestrictedEquivalence
public import Wormholes.BUGeneratingEmbedding
public import Wormholes.BUDoubleCStar
public import Wormholes.BUYonedaEquivalence
public import Wormholes.BUYonedaDoubleNormal

/-!
# The Yoneda equivalence for 𝒞_BU^vN

Every normal linear †-presheaf on 𝒞_BU^vN is of the form
A ↦ ⟨⟨A | X⟩⟩ for X in 𝒞_BU, up to unitary natural isomorphism.
Morphisms of presheaves are uniformly bounded natural transformations.
Choose the universe of sums to contain the spatial manifolds, the
sector representatives and the Hilbert spaces.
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

/-- The category of normal linear †-presheaves on 𝒞_BU^vN. -/
abbrev VnPresheaf (bordisms : TracePairingData.{u,v,q,r} reflection) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) :=
  WStar.Hilbert.BoundedPresheaf.{max v r t}
    (vNPresentation (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds := traceFolds))

/-- The W*-Cauchy completion of 𝒞_BU^vN as a category of presheaves. -/
abbrev vNYonedaEquivalence :
    CBU.{max v r t} bordisms partitionFunction traceFolds ≌ VnPresheaf.{t} bordisms partitionFunction
      traceFolds :=
  (solution.{t} sectors cylinders).restrictedEquivalence normal_embedding_large
    embedding_generates

theorem vN_unit_unitary (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    (vNYonedaEquivalence.{t} sectors cylinders).unitIso.inv.app X =
      TauCeti.dagger ((vNYonedaEquivalence.{t} sectors cylinders).unitIso.hom.app X) :=
  (solution.{t} sectors cylinders).restricted_unit_unitary normal_embedding_large
    embedding_generates X

theorem vN_counit_unitary (F : VnPresheaf.{t} bordisms partitionFunction traceFolds) :
    (vNYonedaEquivalence.{t} sectors cylinders).counitIso.inv.app F =
      TauCeti.dagger ((vNYonedaEquivalence.{t} sectors cylinders).counitIso.hom.app F) :=
  (solution.{t} sectors cylinders).restricted_counit_unitary normal_embedding_large
    embedding_generates F

/-- The represented presheaf is the restriction of the overlap functor. -/
theorem vN_obj (Y : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    ((vNYonedaEquivalence.{t} sectors cylinders).functor.obj Y).val.obj = embedding.op ⋙ against sectors
      cylinders Y :=
  rfl

/-- An arrow acts by the overlap transformation on the same generators. -/
theorem vN_map {X Y : CBU.{max v r t} bordisms partitionFunction traceFolds} (f : X ⟶ Y) :
    ((vNYonedaEquivalence.{t} sectors cylinders).functor.map f).val =
      Functor.whiskerLeft embedding.op (transform sectors cylinders f) := rfl

/-- Normality of a Hilbert presheaf is exactly unitary representability
by an object in the sum and projection completion. -/
theorem vN_normal_iff_representable
    (F : (CBUvN bordisms partitionFunction traceFolds)ᵒᵖ ⥤ HilbertCat.{0,max v r t} ℂ)
    [F.Additive] [F.Linear ℂ] [F.PreservesDagger] :
    vNPresentation.opposite.Normal WStar.Hilbert.presentation F ↔
      ∃ Y : CBU.{max v r t} bordisms partitionFunction traceFolds,
        ∃ e : embedding.op ⋙ against sectors cylinders Y ≅ F, e.inv = e.hom.dagger :=
  (solution.{t} sectors cylinders).restricted_normal_iff_representable normal_embedding_large
    embedding_generates F

end Overlap
end Wormholes.TracePairingData.CBU
