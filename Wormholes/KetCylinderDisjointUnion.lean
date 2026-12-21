module

public import Wormholes.GeometricContractionShort

/-!
# A disjoint union of the ket bordism and a cylinder

The left insertion is |f⟩_Bord ⊔ (b ∘ c) after identifying
∅ ⊔ A with A. Taking f, b and c all equal to C_A(r) gives
|C_A(r)⟩_Bord ⊔ C_A(2r).
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.BoundaryGeometry

open Filter
open scoped Topology

universe a u₀ v₀ w₀ r₀

variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {reflection : ReflectionData.{u₀,v₀,w₀} Closed Obj}
  {bordisms : TracePairingData.{u₀,v₀,w₀,r₀} reflection} {spatial : bordisms.SpatialData} {disjointUnion :
    bordisms.TensorData}
  {cylinders : bordisms.CylinderSemigroup} {kets : KetBordisms spatial disjointUnion cylinders}
    {boundaryOps : BoundaryOps kets}
  (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) {A B C X : Obj}

include boundaryGeometry

theorem insertion_pair (f b c : bordisms.Hom A A) :
    boundaryOps.pre (boundaryOps.unitL A) (boundaryOps.insertLeft A f b c) =
      disjointUnion.pair (kets.ketBordism A A f) (bordisms.comp b c) := by
  rw [insertLeft, ← boundaryGeometry.action.comp_pre, ← boundaryGeometry.action.post_pre, boundaryGeometry.left,
    ← disjointUnion.interchange, spatial.unit_out]

theorem insertion_union (f b c : bordisms.Hom A A) :
    boundaryOps.insertLeft A f b c =
      boundaryOps.pre (boundaryGeometry.action.inv (boundaryOps.unitL A))
        (disjointUnion.pair (kets.ketBordism A A f) (bordisms.comp b c)) := by
  rw [← boundaryGeometry.insertion_pair f b c, ← boundaryGeometry.action.pre_comp,
    boundaryGeometry.action.inv_comp, boundaryGeometry.action.pre_ident]

theorem insertion_cylinder (A : Obj) (r : ℝ) (hr : 0 < r) :
    boundaryOps.insertLeft A (cylinders.cyl A r) (cylinders.cyl A r) (cylinders.cyl A r) =
      boundaryOps.pre (boundaryGeometry.action.inv (boundaryOps.unitL A))
        (disjointUnion.pair (kets.ketBordism A A (cylinders.cyl A r)) (cylinders.cyl A (r+r))) := by
  rw [boundaryGeometry.insertion_union, cylinders.add A r r hr hr]

end Wormholes.TracePairingData.BoundaryOps.BoundaryGeometry
