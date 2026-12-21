module

public import Wormholes.SourceFixedCover

/-!
# Continuity of the class obtained by gluing to a fixed complement

Assume `ContinuousDescent`. For a nonempty parameter interval, fix
one gluing and use its underlying compact space K throughout. The
common cover identifies the points of each other gluing with K.
A gluing representative at each t proves that its atlas is effective.

The chart coordinates and pairs of maps of germs vary continuously.
Descend to the class over K, then forget the identification with K.
The result is continuity of the closed 𝓧-isomorphism class. There
is no need to select representatives continuously.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ
open GermRep Set TopologicalSpace GeometricAmplitude
open scoped Topology

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}


namespace RegionFamily

variable {κ : Type w} {D : κ → CoorientedGermRep sources} {mapTopology : sources.XLocalDiffeomorphTopology}
  {I : Set ℝ}
  (r : RegionFamily mapTopology I D) (boundaryUnion : BoundaryUnion D)
    (y : RegionWithBoundaryMap boundaryUnion.apex.germRep)
open CompactDiagram


attribute [local instance] RegionFamily.finite

variable {r boundaryUnion y} {t : I} {K : Type u} [TopologicalSpace K] [T2Space K]
  (p : r.FixedParameters) (c : (p.diagram boundaryUnion y).Cover K)

namespace GluingRepresentative

variable (u : r.GluingRepresentative boundaryUnion y t)

def charted : XManifoldOn sources K :=
  ⟨u.data,(c.homeo (u.cover p)).trans (homeomorph u.whole)⟩

def lift : (p.atlas boundaryUnion y t).Lift c (u.charted p c) where
  patchMap i := u.leg i ≫ u.whole.hom
  baseMap := u.fixedInclusion ≫ u.whole.hom
  left i x := by
    change point (u.leg i ≫ u.whole.hom) (p.coord i t x) =
      point u.whole.hom (c.homeo (u.cover p) (c.left i x))
    erw [point_comp,Cover.homeo_left]
    rfl
  right z := by
    change point (u.fixedInclusion ≫ u.whole.hom) z = point u.whole.hom (c.homeo (u.cover p) (c.right z))
    erw [point_comp,Cover.homeo_right]
    rfl
  comm j := by
    change r.boundaryMaps j t ≫ u.leg _ ≫ u.whole.hom = r.incoming boundaryUnion y j ≫ u.fixedInclusion ≫
      u.whole.hom
    rw [← Category.assoc,u.comm,Category.assoc]

def localData : EffectiveAtlas c r.ambient y.region.ambient :=
  ⟨p.atlas boundaryUnion y t,_,⟨u.lift p c⟩⟩

theorem recovers [Finite κ] : XManifoldOn.forget (u.localData p c).descend =
    sources.classOf u.data.1 u.data.2 := by
  rw [(u.localData p c).descend_eq (u.lift p c)]
  rfl

end GluingRepresentative

variable [Finite κ] {structureTopology : sources.XStructureTopology}

omit [Finite κ] in
theorem FixedParameters.continuous_local (u : ∀ t : I, r.GluingRepresentative boundaryUnion y t) :
    Continuous[inferInstance,EffectiveAtlas.topology mapTopology c r.ambient y.region.ambient]
      (fun t => (u t).localData p c) := by
  apply EffectiveAtlas.continuous_of_coordinates
  · exact p.continuous
  · exact continuous_snd.subtype_val
  · exact r.varies
  · intro j
    let _ := mapTopology.onGerms (r.overlap j) y.region.ambient
    exact continuous_const (X := I)
      (y := (r.incoming boundaryUnion y j ≫ sub _ (subset_univ _) :
        XLocalDiffeomorphTopology.GermInto (r.overlap j) y.region.ambient))

include p in
/-- A family of compact pieces with fixed parameters and a fixed
complement gives a continuous family of glued classes. Both sets
of maps on the overlaps include their 𝓧-identifications. -/
theorem continuous_of_descent (h : structureTopology.ContinuousDescent.{u,v,h,v',u',w} mapTopology)
    (z : I → sources.ClosedIsoClass) (hz : ∀ t, GluedClass (r.boundaryMap boundaryUnion t) y.boundaryMap (z t)) :
    Continuous[inferInstance,structureTopology.classes] z := by
  let _ := structureTopology.classes
  rcases isEmpty_or_nonempty ↥I with he | hn
  · exact continuous_iff_continuousAt.mpr fun x => isEmptyElim x
  obtain ⟨s⟩ := hn
  choose u hu using fun t => representative_of_glued (hz t)
  let K := ↥(u s).total.carrier
  let _ := isCompact_iff_compactSpace.mp (u s).compact
  let c := (u s).cover p
  let _ := EffectiveAtlas.topology mapTopology c r.ambient y.region.ambient
  let _ := XManifoldOn.topology structureTopology K
  have eq : (fun t => XManifoldOn.forget ((u t).localData p c).descend) = z :=
    funext fun t => ((u t).recovers p c).trans (hu t)
  rw [← eq]
  exact (XManifoldOn.continuous_forget structureTopology K).comp
    ((h c r.ambient y.region.ambient).comp (p.continuous_local c u))

end RegionFamily
end Wormholes.Source.SmoothStack
