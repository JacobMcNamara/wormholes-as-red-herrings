module

public import Wormholes.HeadSwap
public import Wormholes.PowerTail
public import Wormholes.ProjectionTriangles

/-!
# The adjacent permutation is the head swap

The existing postcomposition cancellation law identifies reassociation
with the inverse completed associator. Thus the geometric front swap
restricts to the head swap on tensor-power projections.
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

/-- Reassociation is the inverse completed associator, by the existing
cancellation law on every incoming bordism. -/
theorem post_reassoc_eq_symm {A B C T : Obj}
    (z : bordisms.HSHom partitionFunction T (disjointUnion.obj A (disjointUnion.obj B C))) :
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction T (boundaryOps.reassoc A B C) z =
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction T (boundaryOps.assoc A B C)).symm z := by
  apply (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction T (boundaryOps.assoc A B C)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have he := symmetricLaws.ketBoundaryIsos.postUnitary_mul partitionFunction (boundaryOps.assoc A B C)
    (boundaryOps.reassoc A B C)
    (boundaryOps.ident (disjointUnion.obj A (disjointUnion.obj B C)))
    (fun f => (symmetricLaws.posts.ident f).trans (symmetricLaws.posts.assoc_reassoc f).symm) z
  rw [symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction _ symmetricLaws.posts.ident] at he
  exact he.symm

/-- The geometric front swap, after association, is the paired swap
followed by association. -/
theorem post_frontSwap_assoc {A B T : Obj}
    (z : bordisms.HSHom partitionFunction T (disjointUnion.obj (disjointUnion.obj A A) B)) :
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction T (boundaryOps.frontSwap A B)
        (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction T (boundaryOps.assoc A A B) z) =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction T (boundaryOps.assoc A A B)
        (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction T (boundaryOps.pair (boundaryOps.swap A A)
          (boundaryOps.ident B)) z) := by
  rw [frontSwap, symmetricLaws.ketBoundaryIsos.postUnitary_mul partitionFunction _ _ _
    (symmetricLaws.posts.comp _ _),
    symmetricLaws.ketBoundaryIsos.postUnitary_mul partitionFunction _ _ _ (symmetricLaws.posts.comp _ _),
      symmetricLaws.post_reassoc_eq_symm,
    LinearIsometryEquiv.symm_apply_apply]

/-- The head swap is the restriction of the geometric front swap, at every
incoming boundary and for arbitrary represented projection objects. -/
theorem headSwap_front_val {V X : ProjectorImage bordisms partitionFunction traceFolds} (v : V.HSProjector)
    (x : X.HSProjector) :
    (symmetricLaws.headSwap v v x).hom.val = fun T =>
      (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.frontSwap V.obj X.obj) T).comp
        ((symmetricLaws.prod V (symmetricLaws.prod V X)).projector T) := by
  have ht := symmetricLaws.tensorHom_post_val (boundaryOps.swap V.obj V.obj) (boundaryOps.ident X.obj)
    (symmetricLaws.swapIso v v).hom (𝟙 X) rfl (symmetricLaws.identity_post_val X)
  funext T
  apply ContinuousLinearMap.ext
  intro b
  have hi : symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.assoc V.obj V.obj X.obj) T
        ((symmetricLaws.assocIso v v x).inv.val T b) = (symmetricLaws.prod V (symmetricLaws.prod V
          X)).projector T b := by
    have he := congrArg (fun f : symmetricLaws.prod V (symmetricLaws.prod V X) ⟶ symmetricLaws.prod V
      (symmetricLaws.prod V X) =>
      f.val T b) (symmetricLaws.assocIso v v x).inv_hom_id
    change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.assoc V.obj V.obj X.obj) T
      ((symmetricLaws.prod (symmetricLaws.prod V V) X).projector T ((symmetricLaws.assocIso v v x).inv.val
        T b)) =
        (symmetricLaws.prod V (symmetricLaws.prod V X)).projector T b at he
    rwa [(symmetricLaws.assocIso v v x).inv.property.2.1] at he
  rw [symmetricLaws.headSwap_hom]
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.assoc V.obj V.obj X.obj) T
      ((symmetricLaws.prod (symmetricLaws.prod V V) X).projector T
        ((symmetricLaws.tensorMap (symmetricLaws.swapIso v v).hom (𝟙 X)).val T ((symmetricLaws.assocIso v v
          x).inv.val T b))) =
    symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.frontSwap V.obj X.obj) T
      ((symmetricLaws.prod V (symmetricLaws.prod V X)).projector T b)
  rw [(symmetricLaws.tensorMap (symmetricLaws.swapIso v v).hom (𝟙 X)).property.2.1]
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.assoc V.obj V.obj X.obj) T
      ((symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing
        (symmetricLaws.swapIso v v).hom (𝟙 X)).val T ((symmetricLaws.assocIso v v x).inv.val T b)) = _
  rw [ht]
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.assoc V.obj V.obj X.obj) T
      (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.pair (boundaryOps.swap V.obj
        V.obj) (boundaryOps.ident X.obj)) T
        ((symmetricLaws.prod (symmetricLaws.prod V V) X).projector T ((symmetricLaws.assocIso v v x).inv.val
          T b))) = _
  rw [(symmetricLaws.assocIso v v x).inv.property.2.1]
  exact (symmetricLaws.post_frontSwap_assoc ((symmetricLaws.assocIso v v x).inv.val T b)).symm.trans
    (congrArg (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.frontSwap V.obj X.obj)
      T) hi)

/-- The adjacent transposition on a tensor power is its restricted head swap.
No additional inverse-association law is needed. -/
theorem powerAction_headSwap (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (i : sectors.Index) (n : ℕ) :
    (symmetricLaws.powerAction sectors i (n+2) (Equiv.swap 0 1)).hom =
      (symmetricLaws.headSwap ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
        ((sectors.rep i).hsProjector cylinders (sectors.minimal i)) (symmetricLaws.powerHSProjector sectors
          i n)).hom := by
  apply Subtype.ext
  rw [symmetricLaws.powerAction_hom_val, symmetricLaws.headSwap_front_val,
    (symmetricLaws.perms (sectors.rep i).obj).front]
  rfl

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
