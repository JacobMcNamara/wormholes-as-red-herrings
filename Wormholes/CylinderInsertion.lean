module

public import Wormholes.EqualLengthContractions

/-!
# Factoring off cylinders in the two contractions of ket bordisms

First write f = a ∘ C_A(3r) for all sufficiently small r > 0.
We use this factorization in the two insertions of |f⟩_Bord into a
disjoint union with a second bordism.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
universe a u₀ v₀ w₀ r₀ h h'
variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u₀,v₀,w₀} Closed Obj} {bordisms : TracePairingData.{u₀,v₀,w₀,r₀} reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders}

namespace BoundaryOps
variable {boundaryOps : BoundaryOps kets} {A X Y T : Obj}

variable (boundaryGeometry : boundaryOps.BoundaryGeometry)

omit [CommMonoid Closed] in
theorem cut_three (cylinders : bordisms.CylinderSemigroup) (f : bordisms.Hom A A) :
    ∃ t : ℝ, 0 < t ∧ ∀ r, 0 < r → r < t →
      ∃ a : bordisms.Hom A A, f = bordisms.comp a (cylinders.cyl A (r + (r + r))) := by
  obtain ⟨s,hs,y,hy⟩ := cylinders.cut (bordisms.dag f)
  refine ⟨s/3, by positivity, ?_⟩
  intro r hr h
  let t := r + (r+r)
  have ht : 0 < t := by dsimp [t]; positivity
  have hst : 0 < s-t := by dsimp [t]; linarith
  refine ⟨bordisms.comp (bordisms.dag y) (cylinders.cyl A (s-t)), ?_⟩
  have h' := congrArg bordisms.dag hy
  rw [bordisms.reverse, cylinders.self _ _ hs, bordisms.invol] at h'
  rw [bordisms.assoc, ← cylinders.add _ _ _ hst ht, sub_add_cancel]
  exact h'.symm

include boundaryGeometry in
theorem insertLeft_slide (f b c d : bordisms.Hom A A) :
    boundaryOps.insertLeft A f (bordisms.comp b c) d = boundaryOps.insertLeft A f b (bordisms.comp c d) := by
  rw [insertLeft, insertLeft, boundaryGeometry.unitorLaws.left, ← bordisms.assoc, ← disjointUnion.interchange,
    spatial.unit_out]

include boundaryGeometry in
theorem insertRight_slide (f : bordisms.Hom A A) (b c d : bordisms.Hom (kets.bar A) (kets.bar A)) :
    boundaryOps.insertRight A f (bordisms.comp b c) d = boundaryOps.insertRight A f b (bordisms.comp c d) := by
  rw [insertRight, insertRight, boundaryGeometry.unitorLaws.right, ← bordisms.assoc, ← disjointUnion.interchange, spatial.unit_out]

theorem insertLeft_split (r : ℝ) (hr : 0 < r) (a b c d : bordisms.Hom A A) :
    boundaryOps.insertLeft A (bordisms.comp a (cylinders.cyl A (r + (r+r)))) (bordisms.comp b c) d =
    bordisms.comp (disjointUnion.pair (disjointUnion.pair (bordisms.comp a (cylinders.cyl A r))
      (cylinders.cyl (kets.bar A) r)) b)
      (boundaryOps.insertLeft A (cylinders.cyl A r) c d) := by
  rw [insertLeft, insertLeft, ← bordisms.assoc, ← disjointUnion.interchange,
      kets.slide _ _ _ hr hr, bordisms.assoc, ← cylinders.add A _ _ hr (add_pos hr hr)]

theorem insertLeft_extend (r : ℝ) (hr : 0 < r) (b c d : bordisms.Hom A A) :
    boundaryOps.insertLeft A (cylinders.cyl A (r + (r+r))) (bordisms.comp b c) d =
    bordisms.comp (disjointUnion.pair (disjointUnion.pair (cylinders.cyl A r) (cylinders.cyl (kets.bar A) r)) b)
      (boundaryOps.insertLeft A (cylinders.cyl A r) c d) := by
  rw [insertLeft, insertLeft, ← bordisms.assoc, ← disjointUnion.interchange,
    kets.slide _ _ _ hr hr, ← cylinders.add A _ _ hr (add_pos hr hr)]

theorem insertRight_extend (r : ℝ) (hr : 0 < r) (b c d : bordisms.Hom (kets.bar A) (kets.bar A)) :
    boundaryOps.insertRight A (cylinders.cyl A (r + (r+r))) (bordisms.comp b c) d =
    bordisms.comp (disjointUnion.pair b (disjointUnion.pair (cylinders.cyl A r) (cylinders.cyl (kets.bar A) r)))
      (boundaryOps.insertRight A (cylinders.cyl A r) c d) := by
  rw [insertRight, insertRight, ← bordisms.assoc, ← disjointUnion.interchange,
    kets.slide _ _ _ hr hr, ← cylinders.add A _ _ hr (add_pos hr hr)]

end BoundaryOps
end Wormholes.TracePairingData
