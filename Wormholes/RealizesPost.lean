module
public import Wormholes.HSProjectorOperations
public import Wormholes.TensoratorComponents

/-!
# Supported arrows realizing geometric postcomposition

The property is an equality of whole regular multiplier families. A source
witness detects it on a single completed arrow, so tensor closure does not
require a decomposition of arbitrary completed arrows into pure tensors.
-/
@[expose] public noncomputable section
open CategoryTheory
namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V X' Y' : ProjectorImage bordisms partitionFunction traceFolds}

/-- A supported arrow is geometric postcomposition restricted to its source projection. -/
def RealizesPost (u : boundaryOps.Iso X.obj Y.obj) (f : X ⟶ Y) : Prop :=
  f.val = fun A => (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction u A).comp (X.projector A)

theorem realizesPost_ident (X : ProjectorImage bordisms partitionFunction traceFolds) :
    symmetricLaws.RealizesPost (boundaryOps.ident X.obj) (𝟙 X) := by
  unfold RealizesPost
  funext A
  ext w
  change X.projector A w = symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.ident
    X.obj) (X.projector A w)
  exact (symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction (boundaryOps.ident X.obj)
    symmetricLaws.posts.ident _).symm

/-- Realized geometric postcompositions compose in the categorical order. -/
theorem realizesPost_comp (u : boundaryOps.Iso X.obj Y.obj) (v : boundaryOps.Iso Y.obj V.obj)
    (f : X ⟶ Y) (g : Y ⟶ V) (hf : symmetricLaws.RealizesPost u f) (hg : symmetricLaws.RealizesPost v g) :
    symmetricLaws.RealizesPost (boundaryOps.comp v u) (f ≫ g) := by
  unfold RealizesPost at hf hg ⊢
  funext A
  ext w
  change g.val A (f.val A w) = symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.comp
    v u) A (X.projector A w)
  rw [hg, ContinuousLinearMap.comp_apply, f.property.2.1, hf, ContinuousLinearMap.comp_apply]
  exact (symmetricLaws.ketBoundaryIsos.postUnitary_mul partitionFunction v u (boundaryOps.comp v u)
    (symmetricLaws.posts.comp v u) _).symm

/-- A source witness determines whether the entire supported arrow realizes a relabeling. -/
theorem realizesPost_iff_outKet (x : X.HSProjector) (u : boundaryOps.Iso X.obj Y.obj) (f : X ⟶ Y) :
    symmetricLaws.RealizesPost u f ↔ x.outKet f = symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction
      X.obj u x.ket := by
  constructor
  · exact symmetricLaws.outKet_post x u f
  · intro hf
    unfold RealizesPost
    rw [← x.outKet_regular f, hf]
    funext A
    ext w
    change compose partitionFunction traceFolds A X.obj Y.obj (symmetricLaws.ketBoundaryIsos.postUnitary
      partitionFunction X.obj u x.ket) w =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A u (X.projector A w)
    rw [← x.eq]
    exact (symmetricLaws.ketBoundaryIsos.postUnitary_compose partitionFunction symmetricLaws.glue traceFolds
      u x.ket w).symm

/-- Tensor products of realized arrows realize the parallel geometric identification. -/
theorem realizesPost_tensor (x : X.HSProjector) (y : Y.HSProjector)
    (u : boundaryOps.Iso X.obj X'.obj) (v : boundaryOps.Iso Y.obj Y'.obj)
    (f : X ⟶ X') (g : Y ⟶ Y') (hf : symmetricLaws.RealizesPost u f) (hg : symmetricLaws.RealizesPost v g) :
    symmetricLaws.RealizesPost (boundaryOps.pair u v) (symmetricLaws.tensorMap f g) := by
  apply (symmetricLaws.realizesPost_iff_outKet (Y := symmetricLaws.prod X' Y')
    (symmetricLaws.prodHSProjector x y)
    (boundaryOps.pair u v) (symmetricLaws.tensorMap f g)).mpr
  rw [symmetricLaws.outKet_tensor x y f g, symmetricLaws.outKet_post x u f hf, symmetricLaws.outKet_post y
    v g hg]
  exact (symmetricLaws.ketBoundaryIsos.postUnitary_tensor partitionFunction u v (symmetricLaws.posts.pair u
    v) x.ket y.ket).symm

/-- Postcomposing an arbitrary outgoing arrow acts on its represented ket. -/
theorem outKet_comp_post (x : X.HSProjector) (u : boundaryOps.Iso Y.obj V.obj)
    (f : X ⟶ Y) (g : Y ⟶ V) (hg : symmetricLaws.RealizesPost u g) :
    x.outKet (f ≫ g) = symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X.obj u (x.outKet f) := by
  change g.val X.obj (f.val X.obj x.ket) = _
  rw [hg, ContinuousLinearMap.comp_apply, f.property.2.1]
  rfl

/-- A geometric right inverse realizes the inverse of a supported isomorphism. -/
theorem realizesPost_inverse (u : boundaryOps.Iso X.obj Y.obj) (v : boundaryOps.Iso Y.obj X.obj)
    (e : X ≅ Y) (hu : symmetricLaws.RealizesPost u e.hom)
    (hc : ∀ {A} (f : bordisms.Hom A Y.obj), boundaryOps.post u (boundaryOps.post v f) = f) :
    symmetricLaws.RealizesPost v e.inv := by
  unfold RealizesPost
  funext A
  ext w
  change e.inv.val A w = symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A v (Y.projector A w)
  apply (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A u).injective
  have hi := congrArg (fun f : Y ⟶ Y => f.val A w) e.inv_hom_id
  change e.hom.val A (e.inv.val A w) = Y.projector A w at hi
  rw [hu, ContinuousLinearMap.comp_apply, e.inv.property.2.1] at hi
  have hc' := symmetricLaws.ketBoundaryIsos.postUnitary_mul partitionFunction u v (boundaryOps.ident Y.obj)
    (fun f => (symmetricLaws.posts.ident f).trans (hc f).symm) (Y.projector A w)
  rw [symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction (boundaryOps.ident Y.obj)
    symmetricLaws.posts.ident] at hc'
  exact hi.trans hc'

/-- The inverse supported associator realizes geometric reassociation. -/
theorem realizesPost_reassoc (x : X.HSProjector) (y : Y.HSProjector) (z : V.HSProjector) :
    symmetricLaws.RealizesPost (boundaryOps.reassoc X.obj Y.obj V.obj) (symmetricLaws.assocIso x y z).inv :=
  symmetricLaws.realizesPost_inverse (X := symmetricLaws.prod (symmetricLaws.prod X Y) V)
    (Y := symmetricLaws.prod X (symmetricLaws.prod Y V))
    (boundaryOps.assoc X.obj Y.obj V.obj) (boundaryOps.reassoc X.obj Y.obj V.obj)
    (symmetricLaws.assocIso x y z) rfl symmetricLaws.posts.assoc_reassoc

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
