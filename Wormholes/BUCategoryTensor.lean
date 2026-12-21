module

public import Wormholes.BUMonoidalLinear
public import Wormholes.BUPresentation
public import WStar.TensorGenerators

/-!
# The normal tensor product on the completed category

The two whiskerings are continuous for the very same coefficient
preduals used by the completion theorem.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open TauCeti

namespace Wormholes.TensorPresentation

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [∀ X Y : C, Norm (X ⟶ Y)]

/-- Separate normality on the underlying tensor and arrow operations. -/
structure Normal (targetStructure : WStar.Presentation C) (t : C → C → C)
    (m : ∀ {X Y V W : C}, (X ⟶ Y) → (V ⟶ W) → (t X V ⟶ t Y W)) : Prop where
  left : ∀ X Y V, (targetStructure.hom Y V).Normal (targetStructure.hom (t X Y) (t X V)) (fun f => m (𝟙 X) f)
  right : ∀ X Y V, (targetStructure.hom Y V).Normal (targetStructure.hom (t Y X) (t V X)) (fun f => m f (𝟙 X))
  adjoint : ∀ {X Y V W} (f : X ⟶ Y) (g : V ⟶ W), dagger (m f g) = m (dagger f) (dagger g)

theorem tensorAction (p : TensorPresentation C) (targetStructure : WStar.Presentation C)
    (h : Normal targetStructure p.obj p.map) :
    letI := p.monoidal
    targetStructure.TensorAction :=
  letI := p.monoidal
  { left := h.left, right := h.right, adjoint := h.adjoint }

end Wormholes.TensorPresentation

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (C : boundaryOps.FaithfulCarrier) (unitorLaws :
    boundaryOps.UnitorLaws)

attribute [local irreducible] tensor tensorMap dagger

set_option maxHeartbeats 130000

theorem hom_normal {X Y V W : CBU.{w} bordisms partitionFunction traceFolds} (g : (X ⟶ Y) → (V ⟶ W))
    (h : Continuous (fun φ : WeakDual ℂ (Predual X Y) => weak (g (fromWeak φ)))) :
    (presentation.hom X Y).Normal (presentation.hom V W) g := h

attribute [local irreducible] presentation

theorem tensorMap_right_normal (X Y V : CBU.{w} bordisms partitionFunction traceFolds) :
    (presentation.hom Y V).Normal (presentation.hom
      (tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue X Y)
        (tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue X V))
      (fun f => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
        (𝟙 X) f) :=
  hom_normal (fun f : Y ⟶ V => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue (𝟙 X) f)
    (continuous_weak_tensorMap_right symmetricLaws.ketBoundaryIsos.partialComposition cylinders
      symmetricLaws.tensorGlue (Y := Y) (Y' := V) (𝟙 X))

theorem tensorMap_left_normal (X Y V : CBU.{w} bordisms partitionFunction traceFolds) :
    (presentation.hom Y V).Normal (presentation.hom
      (tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue Y X)
        (tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue V X))
      (fun f => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue f
        (𝟙 X)) :=
  hom_normal (fun f : Y ⟶ V => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue f (𝟙 X))
    (continuous_weak_tensorMap_left symmetricLaws.ketBoundaryIsos.partialComposition cylinders
      symmetricLaws.tensorGlue (X := Y) (X' := V) (𝟙 X))

theorem tensor_normal : TensorPresentation.Normal (presentation.{w} (partitionFunction := partitionFunction)
    (traceFolds := traceFolds))
    (tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue)
      (tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue) where
  left := tensorMap_right_normal symmetricLaws
  right := tensorMap_left_normal symmetricLaws
  adjoint f g := (tensorMap_dagger symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue f g).symm

theorem tensorAction :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (presentation.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).TensorAction :=
  TensorPresentation.tensorAction (tensorPresentation symmetricLaws C unitorLaws) presentation
    (tensor_normal symmetricLaws)

end Wormholes.TracePairingData.CBU
