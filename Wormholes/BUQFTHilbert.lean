module

public import Wormholes.BUQFTHilbertExtension
public import Wormholes.QFTComparison

/-!
# Application to a unitary functorial QFT

The ket identities follow from gluing and the twist laws. The resulting representation on the original state spaces
is normal, isometric and compatible with the original tensor product.
Every QFT thus has a faithful normal linear dagger extension, unique up
to a unique unitary over the original bordisms.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace Wormholes.TracePairingData.FunctorialQFT

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction :
    PartitionFunction reflection}
  (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction) (L : boundaryOps.GluingIdentities) (twistLaws :
    boundaryOps.TwistLaws)
  {A B V W : Obj}

local notation "traceFolds" => L.presentation.traceFolds
local notation "realization" => QFTWithSpinStatistics.realization (𝒵.toQFTWithBilinearTensorMap.toQFTWithSpinStatistics
  L.isomorphismsOnCylinders twistLaws) L.isomorphismsOnCylinders

open scoped CBUvN CBU

include L twistLaws

theorem norm_linearExtension (c : bordisms.Hom A B →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun f : bordisms.Hom A B => 𝒵.evolution.op f) c‖ =
      ‖vNOfHS partitionFunction traceFolds ((bordisms.homKernel partitionFunction A B).embed c)‖ :=
  EuclideanEvolution.norm_hilbertBordismFunctor_linearExtension traceFolds (realization).presentation c

theorem bounded : 𝒵.evolution.hilbertBordismFunctor.OperatorNormBound partitionFunction traceFolds :=
  EuclideanEvolution.hilbertBordismFunctor_bounded traceFolds (realization).presentation

theorem normal_on_vN :
    CBU.vNPresentation.Normal WStar.Hilbert.presentation
      (EuclideanEvolution.qftOnVn traceFolds (realization).presentation) :=
  EuclideanEvolution.qftOnVn_normal traceFolds (realization).presentation

/-- Naturality of the QFT tensorator for all regular multipliers. -/
theorem tensor_on_vN {leftFamily : bordisms.LeftFamily partitionFunction A B} {leftFamily' :
    bordisms.LeftFamily partitionFunction V W}
    (hT : InBicommutant partitionFunction traceFolds leftFamily) (hV : InBicommutant partitionFunction traceFolds leftFamily')
      (x : 𝒵.evolution.stateSpace A) (y : 𝒵.evolution.stateSpace V) :
    EuclideanEvolution.lift (realization).presentation (L.presentation.partialComposition.product_inBicommutant
      partitionFunction traceFolds cylinders L.presentation.gluing hT hV) (𝒵.pure A V x y) =
      𝒵.pure B W (EuclideanEvolution.lift (realization).presentation hT x) (EuclideanEvolution.lift (realization).presentation
        hV y) :=
  (realization).tensor hT hV x y

theorem universal_hilbertExtension :
    ∃ E : 𝒵.evolution.HilbertExtension traceFolds, E.functor.Faithful ∧
      ∀ N : 𝒵.evolution.HilbertExtension traceFolds, ∃! e : E.functor ≅ N.functor,
        (∀ X, IsUnitary (e.hom.app X)) ∧
        ∀ A, (E.restriction A).hom ≫ e.hom.app (CBU.embedding.obj ⟨A⟩) =
          (N.restriction A).hom :=
  EuclideanEvolution.universal_hilbertExtension traceFolds (realization).presentation

end Wormholes.TracePairingData.FunctorialQFT
