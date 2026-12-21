module

public import Wormholes.SpatialGluingCylinders
public import Wormholes.SpatialGluingMiddlePair

/-!
# Four consecutive cylinders

The translation of each cylinder by the sum of the preceding parameters
gives the inclusions in the glued cylinder. The initial and final maps
give its two boundary identifications.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory ComponentMaps Cylinder

universe w u v k

variable {C : Type u} [Groupoid.{v} C] (F : C ⥤ TopCat.{k}) (X : C)
  {r s t u₀ : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u₀)

def cylinderChain (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u₀) :
    ChainCone (cylinderOut.{w} F X hr) (cylinderIn F X hs) (cylinderOut F X hs)
      (cylinderIn F X ht) (cylinderOut F X ht) (cylinderIn F X hu) :=
  ChainCone.iterated (cylinderCone.{w} F X hs ht)
    (cylinderCone.{w} F X hr (add_pos hs ht)) (cylinderCone.{w} F X (add_pos hr (add_pos hs ht)) hu)

theorem cylinderChain_apex :
    (cylinderChain.{w} F X hr hs ht hu).apex = TopCat.of (CylinderSpace (r+(s+t)+u₀) (F.obj X)) := rfl

theorem cylinderChain_in :
    post F (cylinderIn.{w} F X hr) (cylinderChain.{w} F X hr hs ht hu).firstMap =
      cylinderIn F X (add_pos (add_pos hr (add_pos hs ht)) hu) := rfl

theorem cylinderChain_out :
    post F (cylinderOut.{w} F X hu) (cylinderChain.{w} F X hr hs ht hu).fourthMap =
      cylinderOut F X (add_pos (add_pos hr (add_pos hs ht)) hu) := rfl

end Wormholes.Spatial.Germ.Outward
