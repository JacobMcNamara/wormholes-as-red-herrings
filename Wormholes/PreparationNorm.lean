module

public import Wormholes.UnitArrows
public import Wormholes.ProjectorImage

/-!
# Inner products of preparation arrows

Composing a preparation with the adjoint of another preparation yields
their Hilbert inner product times |∅⟩. The corresponding supported
arrows satisfy the same identity in the projection category.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.SpatialData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  (spatial : bordisms.SpatialData) (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds)

/-- The adjoint pairing of completed preparations is their inner product
times |∅⟩. -/
theorem dagger_compose_preparation {A : Obj} (f g : bordisms.HSHom partitionFunction spatial.empty A) :
    compose partitionFunction traceFolds spatial.empty A spatial.empty (bordisms.dagger partitionFunction f) g =
      (inner ℂ f g) • spatial.emptyKet partitionFunction := by
  calc
    compose partitionFunction traceFolds spatial.empty A spatial.empty (bordisms.dagger partitionFunction f) g =
        inner ℂ (spatial.emptyKet partitionFunction)
          (compose partitionFunction traceFolds spatial.empty A spatial.empty (bordisms.dagger
            partitionFunction f) g) • spatial.emptyKet partitionFunction :=
      spatial.emptyKet_spans partitionFunction _
    _ = (inner ℂ f g) • spatial.emptyKet partitionFunction := by
      rw [← compose_adjoint partitionFunction traceFolds spatial.empty f,
        ContinuousLinearMap.adjoint_inner_right]
      exact congrArg (fun v => inner ℂ v g • spatial.emptyKet partitionFunction)
        (spatial.unit_right partitionFunction traceFolds f)

/-- The inner-product identity for preparations, expressed as a scalar
endomorphism of the unit projection object. -/
theorem preparation_dagger_comp {Y : ProjectorImage bordisms partitionFunction traceFolds}
    (a b : identityProjector partitionFunction traceFolds spatial.empty ⟶ Y)
    (f g : bordisms.HSHom partitionFunction spatial.empty Y.obj)
    (ha : a.val = regularL partitionFunction traceFolds f) (hb : b.val = regularL partitionFunction traceFolds
      g) :
    b ≫ imageDagger partitionFunction traceFolds a =
      (inner ℂ f g) • 𝟙 (identityProjector partitionFunction traceFolds spatial.empty) := by
  apply Subtype.ext
  funext X
  apply ContinuousLinearMap.ext
  intro x
  change bordisms.HSHom partitionFunction X spatial.empty at x
  change (a.val X).adjoint (b.val X x) = (inner ℂ f g) • x
  rw [ha, hb]
  change (compose partitionFunction traceFolds X spatial.empty Y.obj f).adjoint
    (compose partitionFunction traceFolds X spatial.empty Y.obj g x) = (inner ℂ f g) • x
  rw [compose_adjoint partitionFunction traceFolds X f, ← compose_assoc partitionFunction traceFolds,
    spatial.dagger_compose_preparation partitionFunction traceFolds f g, map_smul]
  change (inner ℂ f g) • compose partitionFunction traceFolds X spatial.empty spatial.empty
    (spatial.emptyKet partitionFunction) x = _
  exact congrArg ((inner ℂ f g) • ·) (spatial.unit_left partitionFunction traceFolds x)

end Wormholes.TracePairingData.SpatialData
