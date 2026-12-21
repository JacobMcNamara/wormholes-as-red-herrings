module

public import Wormholes.SourceHigherReconstruction
public import Wormholes.SourceAllBoundaryIdentifications

/-!
# 𝓧-bordisms and Euclidean preparations (§3.1)

A representative of a bordism B ⟶ D consists of a compact region
in a spacetime and two identifications of its boundary with B and D,
including the germs of spacetime. Their images are disjoint, exhaust
the boundary and have the specified incoming and outgoing sides.

`Region.onto` and `Region.arrow_eq` show that the bordisms used by
the proof are exactly these representatives up to 𝓧-isomorphism
respecting both identifications. With no incoming component we get
the preparations in Theorem 1.1(c), see `prepare_onto` and `prepare_eq`.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.HigherSheaf

open CategoryTheory Opposite
open Wormholes.Spatial.Germ
open Coherent
open scoped unitInterval


universe uManifold uVector uModel uSource
variable {VectorSpace : Type uVector} {ModelSpace : Type uModel} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

universe uBoundary
open TopologicalSpace SmoothStack SmoothStack.GermRep SmoothStack.GermRep.Bordism
variable (X : HigherSheaf.{uManifold,uVector,uModel,uSource} smoothModel)

universe uState uOtherState uSum
variable {X} {boundaryModel : Set ModelSpace} {topologies :
  SourceTopology.{uManifold,uVector,uModel,uSource,uBoundary} X}
open UnitaryStructure.Translations
open Wormholes.Spatial Outward


namespace UnitaryGeometry

variable (geometry : UnitaryGeometry boundaryModel topologies)

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000


/-- A representative of a bordism. `valid` includes compactness
and the conditions on all boundary components. -/
structure Region (B D : geometry.Boundaries) where
  region : X.pathGroupoids.GermRep
  incomingMap : BoundaryMaps geometry.unitary.forgetHermitian B region
  outgoingMap : BoundaryMaps geometry.unitary.forgetHermitian D region
  valid : BoundaryIdentifications incomingMap outgoingMap

variable {geometry} {B D : geometry.Boundaries}

namespace Region

def arrow (a : geometry.Region B D) : geometry.Bordism B D :=
  (exists_bordism geometry.unitary.reverses a.valid).choose

theorem represents (a : geometry.Region B D) : RepresentsBordism geometry.unitary.forgetArrowOfTime a.arrow
    a.incomingMap a.outgoingMap :=
  (exists_bordism geometry.unitary.reverses a.valid).choose_spec

theorem onto : Function.Surjective (arrow (geometry := geometry) (B := B) (D := D)) := by
  intro f
  obtain ⟨W,a,b,hf,h⟩ := exists_boundaryIdentifications geometry.unitary.reverses f
  let m : geometry.Region B D := ⟨W,a,b,h⟩
  exact ⟨m,m.represents.eq hf⟩

/-- One 𝓧-isomorphism of germs along the two regions must commute
with both sets of boundary identifications. -/
theorem arrow_eq (a b : geometry.Region B D) :
    a.arrow = b.arrow ↔
      ∃ e : (germs X.pathGroupoids).obj a.region ≅ (germs X.pathGroupoids).obj b.region,
        along a.incomingMap e.hom = b.incomingMap ∧ along a.outgoingMap e.hom = b.outgoingMap :=
  a.represents.eq_iff b.represents

end Region

variable (geometry)

/-- A representative M : ∅ ⟶ B of a Euclidean preparation. -/
abbrev Preparation (B : geometry.Boundaries) := Filling geometry.unitary.forgetHermitian B

def prepare (x : geometry.Preparation B) : geometry.Bordism geometry.unitary.empty B :=
  (x.represents geometry.unitary.reverses).choose

theorem prepare_rep (x : geometry.Preparation B) : x.Represents geometry.unitary.forgetArrowOfTime
    (geometry.prepare x) :=
  (x.represents geometry.unitary.reverses).choose_spec

theorem prepare_onto (B : geometry.Boundaries) :
    Function.Surjective (fun x : geometry.Preparation B => geometry.prepare x) := by
  intro f
  obtain ⟨x,hx⟩ := Filling.exists_rep geometry.unitary.reverses f
  exact ⟨x,Realization.Represents.eq (geometry.prepare_rep x) hx⟩

theorem prepare_eq (x y : geometry.Preparation B) :
    geometry.prepare x = geometry.prepare y ↔
      ∃ e : (germs X.pathGroupoids).obj x.region ≅ (germs X.pathGroupoids).obj y.region,
        along x.boundaryMaps e.hom = y.boundaryMaps := by
  rw [Realization.Represents.eq_iff (geometry.prepare_rep x) (geometry.prepare_rep y)]
  exact ⟨fun ⟨e,_,h⟩ => ⟨e,h⟩,
    fun ⟨e,h⟩ => ⟨e,funext fun i => PEmpty.elim i,h⟩⟩

end UnitaryGeometry
end Wormholes.Source.HigherSheaf
