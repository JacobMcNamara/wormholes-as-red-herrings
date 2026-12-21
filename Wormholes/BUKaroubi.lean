module

public import Wormholes.BUCauchyCompletion

/-!
# The concrete projection model and the dagger Karoubi envelope

On both sides a morphism is determined by the same ambient bounded
operator. The two presentations differ only in how they record support.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

/-- The underlying orthogonal projection in the dagger Karoubi envelope. -/
abbrev asProjection (X : CBU.{w} bordisms partitionFunction traceFolds) : WStar.Projection
    (BUSum.{w} bordisms partitionFunction traceFolds) :=
  ⟨⟨X.ambient, X.projector, X.idempotent⟩, X.self⟩

/-- Forget the concrete norm presentation of the corner. -/
def projectionFunctor : CBU.{w} bordisms partitionFunction traceFolds ⥤ WStar.Projection (BUSum.{w} bordisms
    partitionFunction traceFolds) where
  obj := asProjection
  map {X Y} f := ObjectProperty.homMk (WStar.cornerEquiv X.asProjection.obj Y.asProjection.obj f)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (projectionFunctor (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds)).PreservesDagger where
  map_dagger _ := rfl

set_option maxHeartbeats 600000 in
/-- Restore the supported submodule model of the homs. -/
def ofProjectorFunctor : WStar.Projection (BUSum.{w} bordisms partitionFunction traceFolds) ⥤ CBU.{w} bordisms
    partitionFunction traceFolds where
  obj X := ⟨X.obj.X, X.obj.p, X.obj.idem, X.property⟩
  map f := ⟨f.hom.f, Idempotents.Karoubi.p_comp f.hom, Idempotents.Karoubi.comp_p f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (ofProjectorFunctor (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds)).PreservesDagger where
  map_dagger _ := rfl

/-- CBU models precisely the self-adjoint part of the Karoubi envelope of
Hilbert sums. The comparison is the identity on underlying operators. -/
def projectionEquivalence : CBU.{w} bordisms partitionFunction traceFolds ≌ WStar.Projection
    (BUSum.{w} bordisms partitionFunction traceFolds) where
  functor := projectionFunctor
  inverse := ofProjectorFunctor
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := Category.id_comp (𝟙 X.asProjection)

/-- The concrete splitting realizes the general dagger splitting. -/
theorem asProjection_split {X : CBU.{w} bordisms partitionFunction traceFolds} (e : X ⟶ X) (he : e ≫ e = e)
    (hs : dagger e = e) :
    (split e he hs).asProjection =
      WStar.Projection.range (projectionFunctor.map e) (congrArg projectionFunctor.map he)
        (congrArg projectionFunctor.map hs) := rfl

end Wormholes.TracePairingData.CBU
