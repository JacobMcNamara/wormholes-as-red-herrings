module

public import Wormholes.SpatialGluingFourCylinders
public import Wormholes.SpatialThreeBoundaryIdentifications
public import Wormholes.SpatialTopologicalCoproduct
public import Wormholes.SpatialSupertraceComposition

/-!
# The cylinder contraction in six pieces

Both disjoint unions are genuine topological sums. The two inclusions
of the long pieces retain the identifications of their outer boundaries. The common middle
comparison acts on the original space of each interface.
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
local notation "h₆" => add_pos (add_pos (add_pos hr hr) (add_pos hr hr)) (add_pos hr hr)

def cylinderKetRegion (hr : 0 < r) :
    BoundaryPushout (forgetArrow.chainOut (cylinderOut.{w} F X (add_pos hr hr)) (cylinderIn.{w} F X hr)
      (cylinderOut.{w} F X hr) (D₂))
      (forgetArrow.chainIn (cylinderIn.{w} F X hr) (cylinderOut.{w} F X hr)
        (cylinderIn.{w} F X (add_pos hr hr)) (D₂)) :=
  (cylinderChain.{w} F X (add_pos hr hr) hr hr (add_pos hr hr)).assemble (D₂) (D₂) forgetArrow

theorem cylinderKetRegion_apex :
    (cylinderKetRegion.{w} F X forgetArrow hr).apex = TopCat.of (CylinderSpace (6*r) (F.obj X)) := by
  rw [show 6*r = (r+r)+(r+r)+(r+r) by ring]
  rfl

theorem cylinderKetRegion_start :
    post F (cylinderIn.{w} F X (add_pos hr hr)) ((D₂).rightMap ≫
      (cylinderKetRegion.{w} F X forgetArrow hr).leftMap) =
      cylinderIn F X (h₆) := by
  exact congrArg (post F (cylinderIn.{w} F X (add_pos hr hr)))
    ((cylinderChain.{w} F X (add_pos hr hr) hr hr (add_pos hr hr)).assemble_firstMap (D₂) (D₂) forgetArrow)

theorem cylinderKetRegion_end :
    post F (cylinderOut.{w} F X (add_pos hr hr)) ((D₂).rightMap ≫
      (cylinderKetRegion.{w} F X forgetArrow hr).rightMap) =
      cylinderOut F X (h₆) := by
  exact congrArg (post F (cylinderOut.{w} F X (add_pos hr hr)))
    ((cylinderChain.{w} F X (add_pos hr hr) hr hr (add_pos hr hr)).assemble_fourthMap (D₂) (D₂) forgetArrow)

theorem cylinderKetRegion_compare (s : BoundaryPushout
    (forgetArrow.chainOut (cylinderOut.{w} F X (add_pos hr hr)) (cylinderIn.{w} F X hr)
      (cylinderOut.{w} F X hr) (D₂))
    (forgetArrow.chainIn (cylinderIn.{w} F X hr) (cylinderOut.{w} F X hr) (cylinderIn.{w} F X (add_pos hr hr))
      (D₂))) :
    ∃ i : s.apex ≅ TopCat.of (CylinderSpace ((r+r)+(r+r)+(r+r)) (F.obj X)),
      post F (cylinderIn.{w} F X (add_pos hr hr)) ((D₂).rightMap ≫ s.leftMap ≫ i.hom) = cylinderIn F X (h₆) ∧
      post F (cylinderOut.{w} F X (add_pos hr hr)) ((D₂).rightMap ≫ s.rightMap ≫ i.hom) = cylinderOut F X
        (h₆) := by
  obtain ⟨i,hi,hj⟩ := s.comparison (cylinderKetRegion.{w} F X forgetArrow hr)
  refine ⟨i,?_,?_⟩
  · erw [hi]
    exact cylinderKetRegion_start F X forgetArrow hr
  · erw [hj]
    exact cylinderKetRegion_end F X forgetArrow hr

end Wormholes.Spatial.Germ.Outward
