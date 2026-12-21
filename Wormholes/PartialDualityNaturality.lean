module

public import Wormholes.GeometricAction
public import Wormholes.PartialDualityCylinders

/-!
# Partial duality of disjoint bordisms

Cut cylinders with the same parameter t > 0 and use naturality
for changes of boundary identification. The disjoint union
identity follows from the one on cylinders. If A = B we also
have compatibility with the exchange of the two copies of A.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps.{i} kets}

namespace KetBoundaryIsos.Coherent

variable {ketBoundaryIsos : boundaryOps.KetBoundaryIsos} {gluing : boundaryOps.Gluing}
  (co : ketBoundaryIsos.Coherent gluing) (postLaws : boundaryOps.PostLaws)
  {A B C X Y : Obj}

include co postLaws

/-- Changing the identification of the first outgoing component commutes with duality in the second. -/
theorem dualizeRightOutput_post (u : boundaryOps.Iso A B) (x : bordisms.Hom X (disjointUnion.obj A C)) :
    ketBoundaryIsos.dualizeRightOutput X B C (boundaryOps.post (boundaryOps.pair u (boundaryOps.ident C)) x) =
      boundaryOps.post u (ketBoundaryIsos.dualizeRightOutput X A C x) := by
  obtain ⟨r, hr, y, h⟩ := cylinders.cut x
  rw [co.cylinder _ _ r hr] at h
  obtain ⟨z, hz⟩ := co.dualizeRightOutput_pair (cylinders.cyl C r) y
  rw [← h, ← gluing.post_comp, postLaws.pair, postLaws.ident, hz, hz, gluing.post_comp]

/-- Exchanging the two copies of A commutes with passing the third component to the incoming boundary. -/
theorem dualizeThirdOutput_swap (z : bordisms.Hom (disjointUnion.obj A X)
    (disjointUnion.obj A (disjointUnion.obj A B))) :
    ketBoundaryIsos.dualizeThirdOutput (boundaryOps.post (boundaryOps.frontSwap A B) z) =
      boundaryOps.post (boundaryOps.swap A A) (ketBoundaryIsos.dualizeThirdOutput z) := by
  have h (x : bordisms.Hom (disjointUnion.obj A X) (disjointUnion.obj (disjointUnion.obj A A) B)) :
      boundaryOps.post (boundaryOps.reassoc A A B) (boundaryOps.post (boundaryOps.assoc A A B) x) = x := by
    apply (ketBoundaryIsos.post_equiv (boundaryOps.assoc A A B)).injective
    rw [postLaws.assoc_reassoc]
  rw [dualizeThirdOutput, dualizeThirdOutput, frontSwap, postLaws.comp, postLaws.comp, h,
    co.dualizeRightOutput_post postLaws]

private theorem pre_reassoc_comp {A' B' C' : Obj} (f : bordisms.Hom A' A) (g : bordisms.Hom B' B)
    (h : bordisms.Hom C' C) (x : bordisms.Hom (disjointUnion.obj A (disjointUnion.obj B C)) Y) :
    bordisms.comp (boundaryOps.pre (boundaryOps.reassoc A B C) x) (disjointUnion.pair (disjointUnion.pair f
      g) h) =
      boundaryOps.pre (boundaryOps.reassoc A' B' C') (bordisms.comp x (disjointUnion.pair f
        (disjointUnion.pair g h))) := by
  unfold pre
  rw [bordisms.reverse, disjointUnion.dagger, disjointUnion.dagger, postLaws.reassoc_natural co,
    bordisms.reverse, disjointUnion.dagger, disjointUnion.dagger, bordisms.invol, bordisms.invol, bordisms.invol]

/-- The identity for cylinders implies the disjoint union formula with arbitrary incoming boundaries. -/
theorem dualizeRightOutput_pair_of_cylinder (hc : ketBoundaryIsos.DualityOnCylinderPairs A B C)
    (f : bordisms.Hom Y A) (g : bordisms.Hom X (disjointUnion.obj B C)) :
    ketBoundaryIsos.dualizeRightOutput (disjointUnion.obj Y X) (disjointUnion.obj A B) C (boundaryOps.post
      (boundaryOps.reassoc A B C) (disjointUnion.pair f g)) =
      boundaryOps.pre (boundaryOps.reassoc Y X (kets.bar C))
        (disjointUnion.pair f (ketBoundaryIsos.dualizeRightOutput X B C g)) := by
  obtain ⟨s, hs, f', hf⟩ := cylinders.cut f
  obtain ⟨t, ht, g', hg⟩ := cylinders.cut g
  let r := min s t / 2
  have hr : 0 < r := half_pos (lt_min hs ht)
  have hsr : 0 < s - r :=
    sub_pos.mpr ((half_lt_self (lt_min hs ht)).trans_le (min_le_left _ _))
  have htr : 0 < t - r :=
    sub_pos.mpr ((half_lt_self (lt_min hs ht)).trans_le (min_le_right _ _))
  have ha : cylinders.cyl A s = bordisms.comp (cylinders.cyl A (s-r)) (cylinders.cyl A r) := by
    rw [← cylinders.add _ _ _ hsr hr, sub_add_cancel]
  have hb : cylinders.cyl (disjointUnion.obj B C) t =
      bordisms.comp (disjointUnion.pair (cylinders.cyl B (t-r)) (cylinders.cyl C (t-r)))
        (cylinders.cyl (disjointUnion.obj B C) r) := by
    rw [← co.cylinder _ _ _ htr, ← cylinders.add _ _ _ htr hr, sub_add_cancel]
  rw [← hf, ← hg, ha, hb, disjointUnion.interchange, disjointUnion.interchange, ← gluing.post_comp,
    postLaws.reassoc_natural co, co.dualizeRightOutput_comp, hc r hr, gluing.comp_pre,
    co.pre_reassoc_comp postLaws, ← disjointUnion.interchange, ← disjointUnion.interchange,
      co.dualizeRightOutput_comp]

end KetBoundaryIsos.Coherent

/-- For the exchange on A ⊔ A it suffices to take the cylinder identity with A = B. -/
theorem BoundaryAction.dualityAndSymmetry (L : boundaryOps.BoundaryAction) (ketBoundaryIsos :
    boundaryOps.KetBoundaryIsos) (gluing : boundaryOps.Gluing)
    (postLaws : boundaryOps.PostLaws) (co : ketBoundaryIsos.Coherent gluing) (hc : ∀ A C,
      ketBoundaryIsos.DualityOnCylinderPairs A A C) :
    ketBoundaryIsos.DualityAndSymmetry where
  pair f g := co.dualizeRightOutput_pair_of_cylinder postLaws (hc _ _) f g
  swap := co.dualizeThirdOutput_swap postLaws
  post_pre := L.post_pre

end Wormholes.TracePairingData.BoundaryOps
