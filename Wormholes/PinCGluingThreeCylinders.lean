module

public import Wormholes.PinCSliceConjugation
public import Wormholes.PinCCollarBaseFunctor
public import Wormholes.PinCCylinderPushout
public import Wormholes.SpatialCylinderKetInclusions
public import Wormholes.SpatialConjugateBoundaryMaps

/-!
# Gluing three Pinᶜ cylinders over the underlying spatial manifold

Both maps from the disjoint union of cylinders to the glued cylinder cover
the corresponding maps on the base and commute with the principal
action. The square comparing the two changes of normal is verified
on the full slice.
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

open TracePairingData Wormholes.Spatial
open Wormholes.Spatial.Germ.Outward

open Cylinder

attribute [instance] Collar.normedE Collar.spaceE Collar.normedA
  Collar.spaceA Collar.topologyH Collar.topologyM Collar.charted

universe w
variable {d : Axis L} (A : CollarWithReflections.{r,l,u,v,m,j,a} V b d)
  {t : ℝ} (ht : 0 < t)

theorem slice_bar_square (d : Axis L) :
    (sliceInterface.{r,l,u,v,m,j,a} (V := V) (b := b) d).BarSquare (hermitianLaws d)
      CategoryTheory.Equivalence.refl (sliceBar d) := sliceBar_flip

local notation "X" => A.collar
local notation "Z" => (t+t)+(t+t)+(t+t)
local notation "Y" => CylinderSpace t A.collar.SliceSpace ⊕ CylinderSpace (t+t) A.collar.SliceSpace

theorem ket_left_projection (x : Y) :
    (X).cylinderProj (Z) ((cylinderKetRegion.{w} (sliceFunctor d) A (sliceInterface d) ht).leftMap x) =
      (cylinderKetRegion.{w} (baseFunctor d) A (baseInterface d) ht).leftMap
        (Sum.map ((X).cylinderProj t) ((X).cylinderProj (t+t)) x) := by
  rcases x with x | x
  · exact (congrArg ((X).cylinderProj (Z))
      (cylinderKetRegion_k.{w} (sliceFunctor d) A (sliceInterface d) ht x)).trans
      (cylinderKetRegion_k.{w} (baseFunctor d) A (baseInterface d) ht ((X).cylinderProj _ x)).symm
  · exact (congrArg ((X).cylinderProj (Z))
      (cylinderKetRegion_firstMap.{w} (sliceFunctor d) A (sliceInterface d) ht x)).trans
      (cylinderKetRegion_firstMap.{w} (baseFunctor d) A (baseInterface d) ht ((X).cylinderProj _ x)).symm

theorem ket_left_action (x : Y) (g : pinC V) :
    (cylinderKetRegion.{w} (sliceFunctor d) A (sliceInterface d) ht).leftMap
        (Sum.map (fun y => (X).cylinderAct t y g) (fun y => (X).cylinderAct (t+t) y g) x) =
      (X).cylinderAct (Z) ((cylinderKetRegion.{w} (sliceFunctor d) A (sliceInterface d) ht).leftMap x) g := by
  rcases x with x | x
  · exact (cylinderKetRegion_k.{w} (sliceFunctor d) A (sliceInterface d) ht
      ((X).cylinderAct _ x g)).trans (congrArg (fun y => (X).cylinderAct (Z) y g)
        (cylinderKetRegion_k.{w} (sliceFunctor d) A (sliceInterface d) ht x)).symm
  · exact (cylinderKetRegion_firstMap.{w} (sliceFunctor d) A (sliceInterface d) ht
      ((X).cylinderAct _ x g)).trans (congrArg (fun y => (X).cylinderAct (Z) y g)
        (cylinderKetRegion_firstMap.{w} (sliceFunctor d) A (sliceInterface d) ht x)).symm

theorem ket_right_projection (x : Y) :
    (X).cylinderProj (Z) ((cylinderKetRegion.{w} (sliceFunctor d) A (sliceInterface d) ht).rightMap x) =
      (cylinderKetRegion.{w} (baseFunctor d) A (baseInterface d) ht).rightMap
        (Sum.map ((X).cylinderProj t) ((X).cylinderProj (t+t)) x) := by
  rcases x with x | x
  · exact (congrArg ((X).cylinderProj (Z))
      (cylinderKetRegion_secondMap.{w} (sliceFunctor d) A (sliceInterface d) ht x)).trans
      (cylinderKetRegion_secondMap.{w} (baseFunctor d) A (baseInterface d) ht ((X).cylinderProj _ x)).symm
  · exact (congrArg ((X).cylinderProj (Z))
      (cylinderKetRegion_fourthMap.{w} (sliceFunctor d) A (sliceInterface d) ht x)).trans
      (cylinderKetRegion_fourthMap.{w} (baseFunctor d) A (baseInterface d) ht ((X).cylinderProj _ x)).symm

theorem ket_right_action (x : Y) (g : pinC V) :
    (cylinderKetRegion.{w} (sliceFunctor d) A (sliceInterface d) ht).rightMap
        (Sum.map (fun y => (X).cylinderAct t y g) (fun y => (X).cylinderAct (t+t) y g) x) =
      (X).cylinderAct (Z) ((cylinderKetRegion.{w} (sliceFunctor d) A (sliceInterface d) ht).rightMap x) g := by
  rcases x with x | x
  · exact (cylinderKetRegion_secondMap.{w} (sliceFunctor d) A (sliceInterface d) ht
      ((X).cylinderAct _ x g)).trans (congrArg (fun y => (X).cylinderAct (Z) y g)
        (cylinderKetRegion_secondMap.{w} (sliceFunctor d) A (sliceInterface d) ht x)).symm
  · exact (cylinderKetRegion_fourthMap.{w} (sliceFunctor d) A (sliceInterface d) ht
      ((X).cylinderAct _ x g)).trans (congrArg (fun y => (X).cylinderAct (Z) y g)
        (cylinderKetRegion_fourthMap.{w} (sliceFunctor d) A (sliceInterface d) ht x)).symm

end Wormholes.PinPlus.PinC.CollarWithReflections
