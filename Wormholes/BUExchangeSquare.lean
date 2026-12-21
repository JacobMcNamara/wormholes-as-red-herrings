module

public import Wormholes.BoundaryGeometry

/-!
# Applying the exchange in Appendix A twice

On a ket with boundary B ⊔ Ā, apply θ_{Ā}, exchange the summands
and identify B with B̄̄. On a second application, move one twist
to the other component using (3.24). The two twists then cancel
and only the identifications with the double conjugates remain.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}

/-- Exchange the output of a folded arrow with its conjugate input.
On an endomorphism this is the given boundary exchange. -/
def exchangePair (boundaryOps : BoundaryOps kets) (A B : Obj) :
    boundaryOps.Iso (disjointUnion.obj B (kets.bar A)) (disjointUnion.obj (kets.bar A)
      (kets.bar (kets.bar B))) :=
  boundaryOps.comp (boundaryOps.pair (boundaryOps.ident _) (boundaryOps.double B))
    (boundaryOps.twistedSwap B (kets.bar A))

theorem exchangePair_self (boundaryOps : BoundaryOps kets) (A : Obj) :
    exchangePair boundaryOps A A = boundaryOps.exchange A := rfl

theorem exchangePair_cylinder (gluing : boundaryOps.Gluing) (A : Obj) {t : ℝ} (ht : 0 < t) :
    boundaryOps.post (exchangePair boundaryOps A A) (kets.ketBordism A A (cylinders.cyl A t)) =
      kets.ketBordism (kets.bar A) (kets.bar A) (cylinders.cyl (kets.bar A) t) := by
  rw [exchangePair_self, gluing.exchange, cylinders.self A t ht, gluing.cylinder A t ht]

variable (boundaryGeometry : boundaryOps.BoundaryGeometry) {A B : Obj}

include boundaryGeometry

/-- Twisting either output of a preparation gives the same bordism. -/
theorem preparation_twist_transfer (x : bordisms.Hom spatial.empty (disjointUnion.obj A B)) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.twist B)) x =
      boundaryOps.post (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident B)) x := by
  have hx := boundaryGeometry.twist x
  rw [boundaryGeometry.twistLaws.empty, boundaryGeometry.action.pre_ident, boundaryGeometry.twist_pair] at hx
  have h := congrArg (boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.twist B))) hx
  rw [← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.pair_comp,
    boundaryGeometry.carrier.ident_comp, boundaryGeometry.twist_invol] at h
  exact h.symm

/-- Applying exchange twice to a bordism ∅ → B ⊔ Ā changes
each outgoing identification by double conjugation. -/
theorem exchangePair_square (x : bordisms.Hom spatial.empty (disjointUnion.obj B (kets.bar A))) :
    boundaryOps.post (exchangePair boundaryOps (kets.bar B) (kets.bar A))
      (boundaryOps.post (exchangePair boundaryOps A B) x) =
      boundaryOps.post (boundaryOps.pair (boundaryOps.double B) (boundaryOps.double (kets.bar A))) x := by
  simp only [exchangePair, BoundaryOps.twistedSwap, boundaryGeometry.action.comp]
  rw [preparation_twist_transfer boundaryGeometry (boundaryOps.post (boundaryOps.pair _ _) _),
    ← boundaryGeometry.action.comp (boundaryOps.pair (boundaryOps.twist _)
      _), ← boundaryGeometry.carrier.pair_comp,
    boundaryGeometry.carrier.comp_ident, boundaryGeometry.carrier.ident_comp,
    ← boundaryGeometry.action.comp (boundaryOps.swap _ _), boundaryGeometry.carrier.swap_natural,
      boundaryGeometry.action.comp,
    ← boundaryGeometry.action.comp (boundaryOps.swap _ _), boundaryGeometry.carrier.swap_invol,
      boundaryGeometry.action.ident,
    ← boundaryGeometry.action.comp (boundaryOps.pair (boundaryOps.double _)
      _), ← boundaryGeometry.carrier.pair_comp,
    boundaryGeometry.carrier.comp_ident, boundaryGeometry.twist_invol,
    ← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.pair_comp, boundaryGeometry.carrier.ident_comp,
      boundaryGeometry.carrier.comp_ident]

/-- For the ket of C_A(t), t > 0, these identifications give
the ket of C_{Ā̄}(t). -/
theorem exchangePair_square_cylinder (gluing : boundaryOps.Gluing) (A : Obj) {t : ℝ} (ht : 0 < t) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.double A) (boundaryOps.double (kets.bar A)))
      (kets.ketBordism A A (cylinders.cyl A t)) =
      kets.ketBordism (kets.bar (kets.bar A)) (kets.bar (kets.bar A)) (cylinders.cyl (kets.bar
        (kets.bar A)) t) := by
  rw [← exchangePair_square boundaryGeometry, exchangePair_cylinder gluing A ht,
    exchangePair_cylinder gluing (kets.bar A) ht]

end Wormholes.TracePairingData.CBU
