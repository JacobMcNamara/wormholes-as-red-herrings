module

public import Wormholes.BUExchangeSquare

/-!
# Changing the boundary identifications of |f⟩_Bord

A unitary isomorphism v ∶ B → C acts on |f⟩_Bord for f ∶ A → B by
v ⊔ 1_{Ā}. To compare the identifications of Ā before and after
exchange, use (3.24) to apply the twist on the other boundary
component and use naturality of the symmetry.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {A B C : Obj}

/-- A change of outgoing identification by v acts on |f⟩_Bord by v ⊔ 1_{Ā}. -/
theorem ketBordism_post_iso (symmetricLaws : boundaryOps.SymmetricLaws) (v : boundaryOps.Iso B C)
    (f : bordisms.Hom A B) :
    kets.ketBordism A C (boundaryOps.post v f) = boundaryOps.post (boundaryOps.pair v (boundaryOps.ident
      (kets.bar A))) (kets.ketBordism A B f) := by
  obtain ⟨t, ht, b, hb⟩ := cylinders.cut (bordisms.dag f)
  have hc := congrArg bordisms.dag hb
  rw [bordisms.reverse, cylinders.self _ _ ht, bordisms.invol] at hc
  have hp := half_pos ht
  rw [← hc, ← symmetricLaws.glue.post_comp, ← add_halves t, ← kets.slide _ _ _ hp hp,
    ← kets.slide _ _ _ hp hp, ← symmetricLaws.glue.post_comp, symmetricLaws.posts.pair,
      symmetricLaws.posts.ident]

/-- The identification of Ā with its double conjugate acts on the second component before the exchange and the first afterwards. -/
theorem exchangePair_second (boundaryGeometry : boundaryOps.BoundaryGeometry) (x : bordisms.Hom spatial.empty
    (disjointUnion.obj B (kets.bar A))) :
    boundaryOps.post (exchangePair boundaryOps (kets.bar (kets.bar A)) B)
        (boundaryOps.post (boundaryOps.pair (boundaryOps.ident B) (boundaryOps.double (kets.bar A))) x) =
      boundaryOps.post (boundaryOps.pair (boundaryOps.double (kets.bar A)) (boundaryOps.ident (kets.bar
        (kets.bar B))))
        (boundaryOps.post (exchangePair boundaryOps A B) x) := by
  simp only [exchangePair, BoundaryOps.twistedSwap, boundaryGeometry.action.comp,
    preparation_twist_transfer boundaryGeometry]
  rw [← boundaryGeometry.action.comp (boundaryOps.pair (boundaryOps.twist B)
    _), ← boundaryGeometry.carrier.pair_comp,
    boundaryGeometry.carrier.comp_ident, boundaryGeometry.carrier.ident_comp,
    ← boundaryGeometry.action.comp (boundaryOps.swap _ _), boundaryGeometry.carrier.swap_natural,
      boundaryGeometry.action.comp,
    ← boundaryGeometry.action.comp (boundaryOps.swap _ _), boundaryGeometry.carrier.swap_natural,
      boundaryGeometry.action.comp]
  simp only [← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.comp_assoc, ← boundaryGeometry.carrier.pair_comp,
    boundaryGeometry.carrier.comp_ident, boundaryGeometry.carrier.ident_comp]

end Wormholes.TracePairingData.CBU
