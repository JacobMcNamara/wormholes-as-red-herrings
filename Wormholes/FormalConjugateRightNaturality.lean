module

public import Wormholes.FormalConjugateRightTransport
public import Wormholes.FormalConjugateLeftNaturality

/-! # Naturality of the right reversal under conjugate-boundary comparison -/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

open TracePairingData

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps.{i} kets} (boundaryGeometry :
    boundaryOps.BoundaryGeometry.{a})

include boundaryGeometry

/-- A twist on the right factor is natural when both factors are relabeled. -/
theorem post_rightTwist_pair_natural {X A A' Y V : Obj}
    (u : boundaryOps.Iso A A') (q : boundaryOps.Iso Y V) (f : bordisms.Hom X (disjointUnion.obj A Y)) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident A') (boundaryOps.twist V))
      (boundaryOps.post (boundaryOps.pair u q) f) =
      boundaryOps.post (boundaryOps.pair u q) (boundaryOps.post (boundaryOps.pair (boundaryOps.ident A)
        (boundaryOps.twist Y)) f) := by
  have hfactor : boundaryOps.pair u q =
      boundaryOps.comp (boundaryOps.pair (boundaryOps.ident A') q) (boundaryOps.pair u (boundaryOps.ident
        Y)) := by
    rw [← boundaryGeometry.carrier.pair_comp,boundaryGeometry.carrier.ident_comp,boundaryGeometry.carrier.comp_ident]
  have hcomm : boundaryOps.comp (boundaryOps.pair (boundaryOps.ident A') (boundaryOps.twist Y))
    (boundaryOps.pair u (boundaryOps.ident Y)) =
      boundaryOps.comp (boundaryOps.pair u (boundaryOps.ident Y)) (boundaryOps.pair (boundaryOps.ident A)
        (boundaryOps.twist Y)) := by
    rw [← boundaryGeometry.carrier.pair_comp,← boundaryGeometry.carrier.pair_comp,boundaryGeometry.carrier.ident_comp,
      boundaryGeometry.carrier.comp_ident,boundaryGeometry.carrier.comp_ident,boundaryGeometry.carrier.ident_comp]
  rw [hfactor,boundaryGeometry.action.comp,boundaryGeometry.action.comp,post_rightTwist_natural boundaryGeometry]
  apply congrArg (boundaryOps.post (boundaryOps.pair (boundaryOps.ident A') q))
  rw [← boundaryGeometry.action.comp,hcomm,boundaryGeometry.action.comp]

/-- Change the two outer boundaries of a right-associated triple. -/
def rightOuterMap (A : Obj) {Y V : Obj} (q : boundaryOps.Iso Y V) :
    boundaryOps.Iso (disjointUnion.obj Y (disjointUnion.obj A Y)) (disjointUnion.obj V (disjointUnion.obj A
      V)) :=
  boundaryOps.pair q (boundaryOps.pair (boundaryOps.ident A) q)

theorem exchangeOuterRight_twist_natural (A : Obj) {Y V : Obj} (q : boundaryOps.Iso Y V) :
    boundaryOps.comp (boundaryOps.comp (boundaryOps.exchangeOuterRight A V)
      (boundaryOps.pair (boundaryOps.ident V) (boundaryOps.twist (disjointUnion.obj A V))))
        (rightOuterMap A q) =
      boundaryOps.comp (rightOuterMap A q)
        (boundaryOps.comp (boundaryOps.exchangeOuterRight A Y) (boundaryOps.pair (boundaryOps.ident Y)
          (boundaryOps.twist (disjointUnion.obj A Y)))) := by
  have htw (W : Obj) (x : boundaryGeometry.carrier.carrier W) :
      boundaryGeometry.carrier.map (boundaryOps.twist W) (boundaryGeometry.carrier.map (boundaryOps.twist
        W) x) = x := by
    have he := congrArg (fun z => boundaryGeometry.carrier.map z x) (boundaryGeometry.twist_invol W)
    simpa only [boundaryGeometry.carrier.comp,boundaryGeometry.carrier.ident] using he
  apply boundaryGeometry.carrier.ext
  intro x
  obtain ⟨x | x,rfl⟩ := (boundaryGeometry.carrier.tensor Y (disjointUnion.obj A Y)).symm.surjective x
  · simp [rightOuterMap,BoundaryOps.exchangeOuterRight,BoundaryOps.twistedSwap,boundaryGeometry.twist_pair,
      boundaryGeometry.carrier.comp,boundaryGeometry.carrier.ident]
  · obtain ⟨x | x,rfl⟩ := (boundaryGeometry.carrier.tensor A Y).symm.surjective x <;>
      simp [rightOuterMap,BoundaryOps.exchangeOuterRight,BoundaryOps.twistedSwap,boundaryGeometry.twist_pair,
        boundaryGeometry.carrier.comp,boundaryGeometry.carrier.ident,htw]

/-- The right reversal is natural on all arrows under simultaneous outer relabeling. -/
theorem post_exchangeOuterRight_natural (A : Obj) {X Y V : Obj} (q : boundaryOps.Iso Y V)
    (f : bordisms.Hom X (disjointUnion.obj Y (disjointUnion.obj A Y))) :
    boundaryOps.post (boundaryOps.exchangeOuterRight A V) (boundaryOps.post (rightOuterMap A q) f) =
      boundaryOps.post (rightOuterMap A q) (boundaryOps.post (boundaryOps.exchangeOuterRight A Y) f) := by
  have hinvol (W : Obj) :
      boundaryOps.comp (boundaryOps.pair (boundaryOps.ident W) (boundaryOps.twist (disjointUnion.obj A W)))
        (boundaryOps.pair (boundaryOps.ident W) (boundaryOps.twist (disjointUnion.obj A W))) =
          boundaryOps.ident (disjointUnion.obj W (disjointUnion.obj A W)) := by
    rw [← boundaryGeometry.carrier.pair_comp,boundaryGeometry.carrier.ident_comp,boundaryGeometry.twist_invol,boundaryGeometry.carrier.pair_ident]
  have he := congrArg (fun z => boundaryOps.post z
      (boundaryOps.post (boundaryOps.pair (boundaryOps.ident Y) (boundaryOps.twist (disjointUnion.obj A Y))) f))
    (exchangeOuterRight_twist_natural boundaryGeometry A q)
  simp only [boundaryGeometry.action.comp] at he
  change boundaryOps.post (boundaryOps.exchangeOuterRight A V)
      (boundaryOps.post (boundaryOps.pair (boundaryOps.ident V) (boundaryOps.twist (disjointUnion.obj A V)))
        (boundaryOps.post (boundaryOps.pair q (boundaryOps.pair (boundaryOps.ident A) q))
          (boundaryOps.post (boundaryOps.pair (boundaryOps.ident Y) (boundaryOps.twist (disjointUnion.obj A
            Y))) f))) = _ at he
  rw [post_rightTwist_pair_natural boundaryGeometry,boundaryGeometry.action.post_invol _ (hinvol Y)] at he
  exact he

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
