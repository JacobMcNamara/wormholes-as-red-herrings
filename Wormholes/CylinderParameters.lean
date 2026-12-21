module

public import Wormholes.CylinderContractionOrders

/-!
# Redistributing the cylinder parameters in a contraction

In a contraction of two copies of |C_A(u)⟩_Bord, replace u by a
smaller s > 0 and increase the parameter of the adjacent cylinder by
u − s. The semigroup law gives the same composite.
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

local notation "ℒ" => boundaryGeometry.leftContraction A
local notation "c[" t "]" => cylinders.cyl A t

def contractCylinders (A : Obj) (s t v : ℝ) : bordisms.Hom A A :=
  let x := boundaryOps.insertLeft A (cylinders.cyl A s) (cylinders.cyl A t) (cylinders.cyl A v)
  (boundaryGeometry.leftContraction A).contract x x

theorem contract_insertLeft_dagger (r : ℝ) (hr : 0 < r) (f b c d : bordisms.Hom A A) :
    let x := boundaryOps.insertLeft A (bordisms.comp f c[r + (r + r)]) (bordisms.comp b c) d
    let y := boundaryOps.insertLeft A c[r + (r + r)] (bordisms.comp (bordisms.comp (bordisms.dag f) b) c) d
    (ℒ).contract x x = (ℒ).contract y y := by
  dsimp only
  rw [insertLeft_split r hr, insertLeft_extend r hr]
  exact (ℒ).transfer _ _ f f c[r] b b (cylinders.cyl (kets.bar A) r)

theorem shorten {s u t : ℝ} (hs : 0 < s) (hu : s < u) (ht : 0 < t) :
    boundaryGeometry.contractCylinders A u t t = boundaryGeometry.contractCylinders A s (u-s+t) t := by
  have h := boundaryGeometry.contract_insertLeft_dagger (s/3) (by positivity) c[u-s] c[t/2] c[t/2] c[t]
  have he : s/3 + (s/3 + s/3) = s := by ring
  have hp := sub_pos.mpr hu
  dsimp only at h
  rw [he, ← cylinders.add _ _ _ hp hs, sub_add_cancel, ← cylinders.add _ _ _ (half_pos ht) (half_pos ht),
    add_halves, cylinders.self _ _ hp, bordisms.assoc, ← cylinders.add _ _ _ (half_pos ht) (half_pos ht),
    add_halves, ← cylinders.add _ _ _ hp ht] at h
  exact h

theorem attach {s u t v : ℝ} (hv : 0 < v) (hu : v + v < u) (ht : 0 < t) :
    boundaryGeometry.contractCylinders A s u t =
      bordisms.comp c[u-(v+v)+t] (bordisms.comp (boundaryGeometry.contractCylinders A s v v) c[u-(v+v)+t]) := by
  have hp := sub_pos.mpr hu
  have h : c[u] = bordisms.comp (bordisms.comp c[v] c[v]) c[u-(v+v)] := by
    rw [← cylinders.add _ _ _ hv hv, ← cylinders.add _ _ _ (add_pos hv hv) hp, add_sub_cancel]
  have he : boundaryOps.insertLeft A c[s] c[u] c[t] =
      bordisms.comp (boundaryOps.insertLeft A c[s] c[v] c[v]) c[u-(v+v)+t] := by
    rw [h, cylinders.add _ _ _ hp ht]
    exact (ℒ).insert_cut _ _ _ _ _
  simp only [contractCylinders, he, CollarContraction.contract,
    bordisms.reverse, ← boundaryGeometry.action.post_comp, bordisms.assoc,
    cylinders.self A _ (add_pos hp ht)]

end Wormholes.TracePairingData.BoundaryOps.BoundaryGeometry
