module

public import Wormholes.FormalConjugateTheory

/-! # Naturality of the left reversal under a middle-boundary comparison -/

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

theorem post_twist_eq_pre {X Y : Obj} (f : bordisms.Hom X Y) :
    boundaryOps.post (boundaryOps.twist Y) f = boundaryOps.pre (boundaryOps.twist X) f := by
  have he := congrArg (boundaryOps.post (boundaryOps.twist Y)) (boundaryGeometry.twist f)
  erw [boundaryGeometry.action.post_invol _ (boundaryGeometry.twist_invol Y)] at he
  exact he.symm

/-- Naturality of the twist on arrows implies centrality under every boundary relabeling. -/
theorem post_twist_natural {X Y V : Obj} (q : boundaryOps.Iso Y V) (f : bordisms.Hom X Y) :
    boundaryOps.post (boundaryOps.twist V) (boundaryOps.post q f) = boundaryOps.post q (boundaryOps.post
      (boundaryOps.twist Y) f) := by
  erw [post_twist_eq_pre boundaryGeometry,post_twist_eq_pre boundaryGeometry,boundaryGeometry.action.post_pre]

theorem rightTwist_factor (A Y : Obj) :
    boundaryOps.pair (boundaryOps.ident A) (boundaryOps.twist Y) =
      boundaryOps.comp (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident Y))
        (boundaryOps.twist (disjointUnion.obj A Y)) := by
  erw [boundaryGeometry.twist_pair,← boundaryGeometry.carrier.pair_comp,boundaryGeometry.twist_invol,boundaryGeometry.carrier.ident_comp]

theorem leftTwist_commutes (A : Obj) {Y V : Obj} (q : boundaryOps.Iso Y V) :
    boundaryOps.comp (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident V))
      (boundaryOps.pair (boundaryOps.ident A) q) =
      boundaryOps.comp (boundaryOps.pair (boundaryOps.ident A) q) (boundaryOps.pair (boundaryOps.twist A)
        (boundaryOps.ident Y)) := by
  erw [← boundaryGeometry.carrier.pair_comp,← boundaryGeometry.carrier.pair_comp,boundaryGeometry.carrier.comp_ident,
    boundaryGeometry.carrier.ident_comp,boundaryGeometry.carrier.ident_comp,boundaryGeometry.carrier.comp_ident]

/-- The same centrality holds for a twist on one factor, even on entangled arrows. -/
theorem post_rightTwist_natural (A : Obj) {X Y V : Obj} (q : boundaryOps.Iso Y V)
    (f : bordisms.Hom X (disjointUnion.obj A Y)) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.twist V))
      (boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) q) f) =
      boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) q) (boundaryOps.post (boundaryOps.pair
        (boundaryOps.ident A) (boundaryOps.twist Y)) f) := by
  calc
    _ = boundaryOps.post (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident V))
        (boundaryOps.post (boundaryOps.twist (disjointUnion.obj A V)) (boundaryOps.post (boundaryOps.pair
          (boundaryOps.ident A) q) f)) := by
      erw [rightTwist_factor boundaryGeometry A V,boundaryGeometry.action.comp]
    _ = boundaryOps.post (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident V))
        (boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) q) (boundaryOps.post (boundaryOps.twist
          (disjointUnion.obj A Y)) f)) := by
      erw [post_twist_natural boundaryGeometry]
    _ = boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) q)
        (boundaryOps.post (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident Y))
          (boundaryOps.post (boundaryOps.twist (disjointUnion.obj A Y)) f)) := by
      erw [← boundaryGeometry.action.comp,leftTwist_commutes boundaryGeometry,boundaryGeometry.action.comp]
    _ = _ := by erw [rightTwist_factor boundaryGeometry A Y,boundaryGeometry.action.comp]

/-- Change the middle boundary in a left-associated triple. -/
def middleMap (A : Obj) {Y V : Obj} (q : boundaryOps.Iso Y V) :
    boundaryOps.Iso (disjointUnion.obj (disjointUnion.obj A Y) A) (disjointUnion.obj (disjointUnion.obj A
      V) A) :=
  boundaryOps.pair (boundaryOps.pair (boundaryOps.ident A) q) (boundaryOps.ident A)

theorem exchangeOuterLeft_twist_natural (A : Obj) {Y V : Obj} (q : boundaryOps.Iso Y V) :
    boundaryOps.comp (boundaryOps.comp (boundaryOps.exchangeOuterLeft A V)
      (boundaryOps.twist (disjointUnion.obj (disjointUnion.obj A V) A))) (middleMap A q) =
      boundaryOps.comp (middleMap A q)
        (boundaryOps.comp (boundaryOps.exchangeOuterLeft A Y) (boundaryOps.twist (disjointUnion.obj
          (disjointUnion.obj A Y) A))) := by
  have htw (W : Obj) (x : boundaryGeometry.carrier.carrier W) :
      boundaryGeometry.carrier.map (boundaryOps.twist W) (boundaryGeometry.carrier.map (boundaryOps.twist
        W) x) = x := by
    have he := congrArg (fun z => boundaryGeometry.carrier.map z x) (boundaryGeometry.twist_invol W)
    simpa only [boundaryGeometry.carrier.comp,boundaryGeometry.carrier.ident] using he
  apply boundaryGeometry.carrier.ext
  intro x
  obtain ⟨x | x,rfl⟩ := (boundaryGeometry.carrier.tensor (disjointUnion.obj A Y) A).symm.surjective x
  · obtain ⟨x | x,rfl⟩ := (boundaryGeometry.carrier.tensor A Y).symm.surjective x <;>
      simp [middleMap,BoundaryOps.exchangeOuterLeft,BoundaryOps.twistedSwap,boundaryGeometry.twist_pair,
        boundaryGeometry.carrier.comp,boundaryGeometry.carrier.ident,htw]
  · simp [middleMap,BoundaryOps.exchangeOuterLeft,BoundaryOps.twistedSwap,boundaryGeometry.twist_pair,
      boundaryGeometry.carrier.comp,boundaryGeometry.carrier.ident]

/-- The left reversal commutes with any change of its middle boundary on all arrows. -/
theorem post_exchangeOuterLeft_natural (A : Obj) {X Y V : Obj} (q : boundaryOps.Iso Y V)
    (f : bordisms.Hom X (disjointUnion.obj (disjointUnion.obj A Y) A)) :
    boundaryOps.post (boundaryOps.exchangeOuterLeft A V) (boundaryOps.post (middleMap A q) f) =
      boundaryOps.post (middleMap A q) (boundaryOps.post (boundaryOps.exchangeOuterLeft A Y) f) := by
  have he := congrArg (fun z => boundaryOps.post z (boundaryOps.post (boundaryOps.twist (disjointUnion.obj
    (disjointUnion.obj A Y) A)) f))
    (exchangeOuterLeft_twist_natural boundaryGeometry A q)
  simp only [boundaryGeometry.action.comp] at he
  erw [post_twist_natural boundaryGeometry,boundaryGeometry.action.post_invol _ (boundaryGeometry.twist_invol
    _)] at he
  exact he

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
