module

public import Wormholes.PinCCollarHermitianEquations
public import Wormholes.PinCBoundaryHermitianStructure
public import Wormholes.SpatialOutwardConjugateDagger

/-!
# Extension of the boundary twist for coupled covers

The functor to covers is faithful. The twist on the boundary extends
precisely when an automorphism of the region induces the nontrivial
deck transformation on each outgoing cover and fixes the indexing
of the components.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial.Germ
open Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

open Wormholes.Spatial
open Wormholes.Spatial.Germ.Outward

universe w c k s y z

variable {d : Axis L} {RegionIndex : Type k} [Groupoid.{s} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d)}

def DeckExtension (boundaryFunctor : RegionIndex ⥤ Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b
    d)) : Prop :=
  ∀ X : RegionIndex, ∃ f : X ⟶ X, (inducedBoundaryMap d).map (boundaryFunctor.map f) =
    Boundary.twist (OrientedCoverWithNormal.deckIso V) ((inducedBoundaryMap d).obj (boundaryFunctor.obj X))

theorem extends_iff_deck :
    TwistExtends boundaryFunctor (boundaryData d) ↔ DeckExtension boundaryFunctor := by
  constructor
  · intro h X
    obtain ⟨f,hf⟩ := h X
    exact ⟨f, (congrArg (inducedBoundaryMap d).map hf).trans (inducedBoundaryMap_twist (boundaryFunctor.obj X))⟩
  · intro h X
    obtain ⟨f,hf⟩ := h X
    exact ⟨f, (inducedBoundaryMap d).map_injective (hf.trans (inducedBoundaryMap_twist (boundaryFunctor.obj
      X)).symm)⟩

theorem move_iff_deck :
    (∀ {A : Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d)} (x : OutgoingIsoClass boundaryFunctor A),
      relabelBoundary (Boundary.twist (twistIso d) A) x = x) ↔ DeckExtension boundaryFunctor :=
  (relabelBoundary_twist_iff (boundaryData d)).trans extends_iff_deck

theorem bar_dagger_of_deck (regionConjugation : RegionConjugation boundaryFunctor (Boundary.map (bar d)))
    (e : DeckExtension boundaryFunctor)
    {A B} (x : BordismIsoClass boundaryFunctor (boundaryData d) A B) :
    Outward.bar (boundaryData d) (hermitianLaws d) regionConjugation
        (dagger (boundaryData d) (hermitianLaws d) regionConjugation x) =
      dagger (boundaryData d) (hermitianLaws d) regionConjugation
        (Outward.bar (boundaryData d) (hermitianLaws d) regionConjugation x) :=
  Outward.bar_dagger (boundaryData d) (hermitianLaws d) regionConjugation (extends_iff_deck.mpr e) x

end Wormholes.PinPlus.PinC.CollarWithReflections
