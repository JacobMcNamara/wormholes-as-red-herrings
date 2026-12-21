module

public import Wormholes.SourceMapSpaces
public import Wormholes.SourceGluingFixedBoundary

/-!
# Germs along a fixed subset with values in a fixed 𝓧-manifold

Fix S ⊆ M and an ambient target N. A point of `GermInto S N` is a
germ along S of an 𝓧-preserving local diffeomorphism to N. We fix
neither the image of S nor the identification of 𝓧-structures.
For example, translation by t takes the initial slice to the slice
at time t in the same spacetime.

Take the final topology for the maps `toGerm` from representatives
on **all** open neighborhoods of S. Thus `continuous_iff_germs` is
a criterion for continuity *out of* this space. A continuous family
of representatives on a common neighborhood gives a sufficient test
for a map *into* it, used in SourceContinuousGerm.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
open GermRep Set TopologicalSpace GeometricAmplitude
open scoped Topology
variable {S X : sources.GermRep} {N : sources.XManifold}


namespace XLocalDiffeomorphTopology

/-- An open neighborhood of the subset where the germ is taken. -/
abbrev DomainNeighborhood (S : sources.GermRep) := {U : Opens S.ambient.base.space // S.carrier ⊆ U}

/-- The whole of N is allowed as target, so the image can vary. -/
abbrev GermInto (S : sources.GermRep) (N : sources.XManifold) :=
  (germs sources).obj S ⟶ (germs sources).obj (onSet N univ)

def toGerm (S : sources.GermRep) (N : sources.XManifold) (U : DomainNeighborhood S)
    (f : part S.ambient U.val ⟶ N) : GermInto S N :=
  (show Chart S.ambient S.carrier (onSet N univ) from
    ⟨U.val,U.property,f,fun _ _ => mem_univ _⟩).germ

theorem toGerm_surjective (S : sources.GermRep) (N : sources.XManifold) :
    Function.Surjective (evaluation (toGerm S N)) := by
  intro a
  obtain ⟨p,rfl⟩ := Chart.exists_rep (M := S.ambient) (K := S.carrier)
    (Y := onSet N univ) a
  exact ⟨⟨⟨p.dom,p.covers⟩,p.app⟩,rfl⟩

variable (mapTopology : sources.XLocalDiffeomorphTopology)

@[instance_reducible] def onGerms (S : sources.GermRep) (N : sources.XManifold) :
    TopologicalSpace (GermInto S N) :=
  letI := mapTopology.hom
  finalTopology (toGerm S N)

theorem continuous_toGerm (S : sources.GermRep) (N : sources.XManifold) (U : DomainNeighborhood S) :
    Continuous[mapTopology.hom _ _,mapTopology.onGerms S N] (toGerm S N U) := by
  let _ := mapTopology.hom
  let _ := mapTopology.onGerms S N
  exact (GeometricAmplitude.continuous_iff (toGerm S N) id).mp continuous_id U

theorem continuous_iff_germs {Y : Type*} [TopologicalSpace Y] (f : GermInto S N → Y) :
    Continuous[mapTopology.onGerms S N,inferInstance] f ↔
      ∀ U, Continuous[mapTopology.hom _ _,inferInstance] (fun x => f (toGerm S N U x)) := by
  let _ := mapTopology.hom
  exact GeometricAmplitude.continuous_iff (toGerm S N) f

end XLocalDiffeomorphTopology

end Wormholes.Source.SmoothStack
