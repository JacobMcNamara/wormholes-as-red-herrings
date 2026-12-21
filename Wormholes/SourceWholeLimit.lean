module

public import Wormholes.SourceWholeChange
public import Wormholes.SourceRelabeledCylinder

/-!
# The limit for an 𝓧-isomorphism of a whole spatial manifold

Give the target the transported Hermitian structures. The resulting
unitary isomorphism induces the strong limit of the cylinders with
boundary identification u, whether the cylinder is taken at the source
or the target. The permutation of components and all identifications of
𝓧-structures are retained. See (4.8) and Appendix B.3.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.HigherSheaf.UnitaryGeometry

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open SmoothStack SmoothStack.GermRep SmoothStack.GermRep.Bordism
open scoped Manifold Topology

universe uManifold uSource uBoundary uState
variable {d : ℕ} {X : HigherSheaf.{uManifold,0,0,uSource} (𝓡 d)}
  {topologies : SourceTopology.{uManifold,0,0,uSource,uBoundary} X} (geometry : UnitaryGeometry
    (halfSpace d) topologies)
  {S S' : Hypersurface X.pathGroupoids}

open Hypersurface
variable (ρ : S.HermitianStructures geometry.unitary)
local notation "B" => Hypersurface.boundary ρ

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000


def wholeXIso (a : S.XIso S') :
    (Boundary.map geometry.unitary.forgetHermitian).obj (B) ⟶ S'.listed :=
  a.listedXIso

abbrev transportedBoundary (a : S.XIso S') : geometry.Boundaries :=
  geometry.transported (B) (geometry.wholeXIso ρ a)

abbrev wholeUnitaryIso (a : S.XIso S') : (B) ⟶ geometry.transportedBoundary ρ a :=
  geometry.liftXIso (B) (geometry.wholeXIso ρ a)

theorem wholeUnitaryIso_underlying (a : S.XIso S') :
    (Boundary.map geometry.unitary.forgetHermitian).map (geometry.wholeUnitaryIso ρ a) = a.listedXIso :=
  geometry.liftXIso_underlying _ _

variable {geometry} {ζ : X.Closed → ℂ} {hζ : geometry.Axioms ζ}
  (𝒵 : geometry.QFT.{_,_,_,_,_,uState} hζ)

theorem tendsto_whole (a : S.XIso S') :
    letI := geometry.topology
    𝒵.StrongLimit (geometry.wholeUnitaryIso ρ a) (cylinderRelabelOutgoing (geometry := geometry)
      (geometry.wholeUnitaryIso ρ a)) ∧
      𝒵.StrongLimit (geometry.wholeUnitaryIso ρ a) (cylinderRelabelIncoming (geometry := geometry)
        (geometry.wholeUnitaryIso ρ a)) :=
  ⟨tendsto_cylinderRelabelOutgoing 𝒵 (geometry.wholeUnitaryIso ρ a),tendsto_cylinderRelabelIncoming 𝒵
    (geometry.wholeUnitaryIso ρ a)⟩

end Wormholes.Source.HigherSheaf.UnitaryGeometry
