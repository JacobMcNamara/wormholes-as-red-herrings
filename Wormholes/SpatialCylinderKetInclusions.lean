module

public import Wormholes.SpatialCylinderContraction

/-!
# The inclusions of all four pieces of the ket bordism of the cylinder

Reading the inclusions on the actual disjoint sums recovers the
translated slab maps. These formulas allow comparison of two
different realizations, for instance a bundle and its base.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory ComponentMaps Cylinder

universe w u v k

variable {Component : Type u} [Groupoid.{v} Component] (F : Component ⥤ TopCat.{k}) (X : Component)
  {hermitianData : Boundary.HermitianData Component} (forgetArrow : ForgetArrowOfTime hermitianData F)
  {r : ℝ} (hr : 0 < r)

local notation "D" => TopCat.of (CylinderSpace r (F.obj X))
local notation "P" => TopCat.of (CylinderSpace (r+r) (F.obj X))
local notation "D₂" => topSum (D) (P)

theorem cylinderKetRegion_firstMap (x : CylinderSpace (r+r) (F.obj X)) :
    (cylinderKetRegion.{w} F X forgetArrow hr).leftMap (Sum.inr x) =
      (cylinderChain.{w} F X (add_pos hr hr) hr hr (add_pos hr hr)).firstMap x :=
  ConcreteCategory.congr_hom
    ((cylinderChain.{w} F X (add_pos hr hr) hr hr (add_pos hr hr)).assemble_firstMap (D₂) (D₂) forgetArrow) x

theorem cylinderKetRegion_secondMap (x : CylinderSpace r (F.obj X)) :
    (cylinderKetRegion.{w} F X forgetArrow hr).rightMap (Sum.inl x) =
      (cylinderChain.{w} F X (add_pos hr hr) hr hr (add_pos hr hr)).secondMap x :=
  ConcreteCategory.congr_hom
    ((cylinderChain.{w} F X (add_pos hr hr) hr hr (add_pos hr hr)).assemble_secondMap (D₂) (D₂) forgetArrow) x

theorem cylinderKetRegion_k (x : CylinderSpace r (F.obj X)) :
    (cylinderKetRegion.{w} F X forgetArrow hr).leftMap (Sum.inl x) =
      (cylinderChain.{w} F X (add_pos hr hr) hr hr (add_pos hr hr)).thirdMap x :=
  ConcreteCategory.congr_hom
    ((cylinderChain.{w} F X (add_pos hr hr) hr hr (add_pos hr hr)).assemble_k (D₂) (D₂) forgetArrow) x

theorem cylinderKetRegion_fourthMap (x : CylinderSpace (r+r) (F.obj X)) :
    (cylinderKetRegion.{w} F X forgetArrow hr).rightMap (Sum.inr x) =
      (cylinderChain.{w} F X (add_pos hr hr) hr hr (add_pos hr hr)).fourthMap x :=
  ConcreteCategory.congr_hom
    ((cylinderChain.{w} F X (add_pos hr hr) hr hr (add_pos hr hr)).assemble_fourthMap (D₂) (D₂) forgetArrow) x

end Wormholes.Spatial.Germ.Outward
