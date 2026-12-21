module

public import Wormholes.SourceWholeSlice
public import Wormholes.SourceConclusion

/-!
# Part (c) for a spatial manifold presented as one hypersurface

A compact hypersurface B can be disconnected. Passing between a
single boundary identification and the list of identifications on
the connected components is a bijection. Therefore both presentations
give the same states M̂(1) and the same closed span in ℋ̃_B.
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

set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 80000


/-- Pass from a single boundary identification on the entire
hypersurface to the corresponding bordism ∅ ⟶ B. -/
def wholeArrow (m : WholeFilling S.toCoorientedGermRep) : geometry.Bordism geometry.unitary.empty (B) :=
  geometry.prepare ((fillings ρ).symm m)

theorem wholeArrow_onto : Function.Surjective (geometry.wholeArrow ρ) :=
  (geometry.prepare_onto (B)).comp (fillings ρ).symm.surjective

theorem wholeArrow_eq (m n : WholeFilling S.toCoorientedGermRep) :
    geometry.wholeArrow ρ m = geometry.wholeArrow ρ n ↔
      ∃ e : (germs X.pathGroupoids).obj m.region ≅ (germs X.pathGroupoids).obj n.region, m.boundaryMap ≫ e.hom = n.boundaryMap := by
  rw [wholeArrow,wholeArrow,geometry.prepare_eq]
  apply exists_congr
  intro e
  constructor
  · intro he
    apply (asFamily ρ).ext
    intro i
    erw [← Category.assoc]
    exact congrFun he i
  · intro he
    funext i
    change ((asFamily ρ).leg i ≫ m.boundaryMap) ≫ e.hom = (asFamily ρ).leg i ≫ n.boundaryMap
    erw [Category.assoc,he]
    rfl

variable {geometry} {ζ : X.Closed → ℂ} {hζ : geometry.Axioms ζ}
  (𝒵 : geometry.QFT.{_,_,_,_,_,uState} hζ)

theorem fixed_from_whole (h : geometry.Invariants hζ 𝒵) :
    letI := geometry.topology
    UnitaryBordism.Cylinders.FullGroup 𝒵 ∧
    (Submodule.span ℂ (Set.range (fun m : WholeFilling S.toCoorientedGermRep =>
      𝒵.evolution.op (geometry.wholeArrow ρ m) 𝒵.evolution.one))).topologicalClosure =
        fixedSubspace (𝒵.action (B)) := by
  let _ := geometry.topology
  have e := (fillings ρ).symm.surjective.range_comp (geometry.prepared hζ 𝒵 (B))
  refine ⟨h.1,?_⟩
  exact (congrArg (fun p : Set (𝒵.evolution.stateSpace (B)) =>
    (Submodule.span ℂ p).topologicalClosure) e).trans (h.2 (B))

/-- Theorem 1.1(c) with one identification of the whole boundary. -/
theorem fixed_hypersurface :
    letI := geometry.topology
    UnitaryBordism.Cylinders.FullGroup 𝒵 ∧
    (Submodule.span ℂ (Set.range (fun m : WholeFilling S.toCoorientedGermRep =>
      𝒵.evolution.op (geometry.wholeArrow ρ m) 𝒵.evolution.one))).topologicalClosure =
        fixedSubspace (𝒵.action (B)) :=
  fixed_from_whole ρ 𝒵 ((geometry.theorem_1_1.{uManifold,0,0,uSource,uBoundary,uState,uState,0,0,0}
    hζ).invariance 𝒵)

end Wormholes.Source.HigherSheaf.UnitaryGeometry
