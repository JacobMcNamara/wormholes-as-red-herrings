module

public import Wormholes.KetBoundaryIsos
public import Wormholes.BoundaryFolding
public import Wormholes.SwapClosure

/-!
# Tracing over one of two exchanged boundary components

For z ∶ A ⊔ X → A ⊔ (A ⊔ B), use partial duality to view z
as a bordism (A ⊔ X) ⊔ B̄ → A ⊔ A. We can then apply the
formula for the trace of the symmetry on A ⊔ A. This gives
the twist θ_A acting on one copy of A while B stays fixed.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders}

/-- Exchange the first two factors of a right-associated triple. -/
def frontSwap (boundaryOps : BoundaryOps.{i} kets) (A B : Obj) :
    boundaryOps.Iso (disjointUnion.obj A (disjointUnion.obj A B)) (disjointUnion.obj A (disjointUnion.obj A
      B)) :=
  boundaryOps.comp (boundaryOps.assoc A A B)
    (boundaryOps.comp (boundaryOps.pair (boundaryOps.swap A A) (boundaryOps.ident B))
      (boundaryOps.reassoc A A B))

namespace KetBoundaryIsos

variable {boundaryOps : BoundaryOps.{i} kets} (ketBoundaryIsos : boundaryOps.KetBoundaryIsos)

/-- Pass B from the outgoing to the incoming boundary, leaving A ⊔ A on the outgoing side. -/
def dualizeThirdOutput {A X B : Obj}
    (z : bordisms.Hom (disjointUnion.obj A X) (disjointUnion.obj A (disjointUnion.obj A B))) :
    bordisms.Hom (disjointUnion.obj (disjointUnion.obj A X) (kets.bar B)) (disjointUnion.obj A A) :=
  ketBoundaryIsos.dualizeRightOutput _ (disjointUnion.obj A A) B (boundaryOps.post (boundaryOps.reassoc A A B) z)

/-- Partial duality in B preserves the trace pairing (3.32). -/
theorem dualizeThirdOutput_gram {A X B : Obj}
    (z w : bordisms.Hom (disjointUnion.obj A X) (disjointUnion.obj A (disjointUnion.obj A B))) :
    bordisms.tracePairing (ketBoundaryIsos.dualizeThirdOutput z) (ketBoundaryIsos.dualizeThirdOutput w) =
      bordisms.tracePairing z w := by
  unfold dualizeThirdOutput
  rw [ketBoundaryIsos.tracePairing_dualizeRightOutput, ketBoundaryIsos.tracePairing_post]

/-- Partial duality in B commutes with disjoint union on the left
and with exchange of the two copies of A. Changes of the incoming
and outgoing boundary identifications commute with each other. -/
structure DualityAndSymmetry : Prop where
  pair : ∀ {A X B} (f : bordisms.Hom A A) (x : bordisms.Hom X (disjointUnion.obj A B)),
    ketBoundaryIsos.dualizeThirdOutput (disjointUnion.pair f x) =
      boundaryOps.pre (boundaryOps.reassoc A X (kets.bar B))
        (disjointUnion.pair f (ketBoundaryIsos.dualizeRightOutput X A B x))
  swap : ∀ {A X B} (z : bordisms.Hom (disjointUnion.obj A X) (disjointUnion.obj A (disjointUnion.obj A B))),
    ketBoundaryIsos.dualizeThirdOutput (boundaryOps.post (boundaryOps.frontSwap A B) z) =
      boundaryOps.post (boundaryOps.swap A A) (ketBoundaryIsos.dualizeThirdOutput z)
  post_pre : ∀ {A B C E} (u : boundaryOps.Iso C E) (v : boundaryOps.Iso A B) (f : bordisms.Hom A C),
    boundaryOps.post u (boundaryOps.pre v f) = boundaryOps.pre v (boundaryOps.post u f)

namespace DualityAndSymmetry

variable {ketBoundaryIsos : boundaryOps.KetBoundaryIsos} (h : ketBoundaryIsos.DualityAndSymmetry)

include h in
/-- The trace pairing with the exchange of the two copies of A gives composition on the first outgoing component with θ_A ∘ g ∘ f†. -/
theorem swap_gram (gluing : boundaryOps.Gluing) (ht : boundaryOps.TraceSwap) (hc : boundaryOps.SwapCoherence)
    {A B X : Obj} (f g : bordisms.Hom A A) (x y : bordisms.Hom X (disjointUnion.obj A B)) :
    bordisms.tracePairing (disjointUnion.pair f x) (boundaryOps.post (boundaryOps.frontSwap A B)
      (disjointUnion.pair g y)) =
      bordisms.tracePairing x (ketBoundaryIsos.partialComposition.composeLeft (bordisms.comp (boundaryOps.post
        (boundaryOps.twist A) g) (bordisms.dag f)) y) := by
  calc
    _ = bordisms.tracePairing (ketBoundaryIsos.dualizeThirdOutput (disjointUnion.pair f x))
        (ketBoundaryIsos.dualizeThirdOutput (boundaryOps.post (boundaryOps.frontSwap A B)
          (disjointUnion.pair g y))) :=
      (ketBoundaryIsos.dualizeThirdOutput_gram _ _).symm
    _ = bordisms.tracePairing (disjointUnion.pair f (ketBoundaryIsos.dualizeRightOutput X A B x))
        (boundaryOps.post (boundaryOps.swap A A) (disjointUnion.pair g (ketBoundaryIsos.dualizeRightOutput
          X A B y))) := by
      rw [h.swap, h.pair, h.pair, h.post_pre, tracePairing_pre ketBoundaryIsos.tracePairing_post]
    _ = bordisms.tracePairing (ketBoundaryIsos.dualizeRightOutput X A B x)
        (bordisms.comp (bordisms.comp (boundaryOps.post (boundaryOps.twist A) g) (bordisms.dag f))
          (ketBoundaryIsos.dualizeRightOutput X A B y)) :=
      hc.pair_swap_gram gluing ht f g _ _
    _ = bordisms.tracePairing x (ketBoundaryIsos.partialComposition.composeLeft (bordisms.comp
      (boundaryOps.post (boundaryOps.twist A) g) (bordisms.dag f)) y) := by
      rw [← ketBoundaryIsos.partialComposition.tracePairing_dualizeRightOutput x
        (ketBoundaryIsos.partialComposition.composeLeft _ y)]
      simp only [TensorData.PartialComposition.composeLeft, Equiv.apply_symm_apply]
      rfl

end DualityAndSymmetry
end KetBoundaryIsos
end Wormholes.TracePairingData.BoundaryOps
