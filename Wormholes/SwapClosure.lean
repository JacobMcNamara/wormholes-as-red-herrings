module

public import Wormholes.BoundaryFolding

/-!
# Closing a swap with one spectator boundary

Express a swap of outgoing boundaries as a twisted swap of incoming
boundaries with one additional twist. The twisted trace law then computes
the trace pairing directly on bordisms.
-/

@[expose] public section

namespace Wormholes.TracePairingData.BoundaryOps

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} (boundaryOps : BoundaryOps.{i} kets)

/-- Coherence laws for the twist and the transposition of two equal boundaries. -/
structure SwapCoherence : Prop where
  invol : ∀ (A X : Obj) (f : bordisms.Hom X A),
    boundaryOps.post (boundaryOps.twist A) (boundaryOps.post (boundaryOps.twist A) f) = f
  twist_dag : ∀ A (f : bordisms.Hom A A),
    boundaryOps.post (boundaryOps.twist A) (bordisms.dag f) = bordisms.dag (boundaryOps.post
      (boundaryOps.twist A) f)
  twist_comp : ∀ A X (f : bordisms.Hom A A) (g : bordisms.Hom X A),
    boundaryOps.post (boundaryOps.twist A) (bordisms.comp f g) = bordisms.comp f (boundaryOps.post
      (boundaryOps.twist A) g)
  twisted : ∀ A (f g : bordisms.Hom A A),
    boundaryOps.post (boundaryOps.twistedSwap A A) (disjointUnion.pair f g) =
      boundaryOps.post (boundaryOps.swap A A) (disjointUnion.pair f (boundaryOps.post (boundaryOps.twist A) g))
  swap_dag : ∀ A (f g : bordisms.Hom A A),
    bordisms.dag (boundaryOps.post (boundaryOps.swap A A) (disjointUnion.pair f g)) =
      boundaryOps.post (boundaryOps.swap A A) (disjointUnion.pair (bordisms.dag g) (bordisms.dag f))

namespace SwapCoherence

variable {boundaryOps} (h : boundaryOps.SwapCoherence) {A X : Obj}

include h

/-- The two twists cancel when the transposition is moved to the input. -/
theorem pre_twistedSwap (a b : bordisms.Hom A A) :
    boundaryOps.pre (boundaryOps.twistedSwap A A) (disjointUnion.pair b (boundaryOps.post (boundaryOps.twist
      A) a)) =
      boundaryOps.post (boundaryOps.swap A A) (disjointUnion.pair a b) := by
  unfold pre
  rw [disjointUnion.dagger, h.twisted, h.swap_dag, ← h.twist_dag, bordisms.invol, bordisms.invol, h.invol]

/-- An ordinary swap closes to a composite with one twist. -/
theorem trace_pair_swap (ht : boundaryOps.TraceSwap) (a b : bordisms.Hom A A) :
    bordisms.bordismTrace (boundaryOps.post (boundaryOps.swap A A) (disjointUnion.pair a b)) =
      bordisms.bordismTrace (bordisms.comp (boundaryOps.post (boundaryOps.twist A) a) b) := by
  rw [← h.pre_twistedSwap, ht, bordisms.cyclic]

/-- The swap in the trace pairing contracts the first pair of arrows
into one twisted endomorphism acting on the second pair. -/
theorem pair_swap_gram (gluing : boundaryOps.Gluing) (ht : boundaryOps.TraceSwap) (f g : bordisms.Hom A A)
    (x y : bordisms.Hom X A) :
    bordisms.tracePairing (disjointUnion.pair f x) (boundaryOps.post (boundaryOps.swap A A)
      (disjointUnion.pair g y)) =
      bordisms.tracePairing x (bordisms.comp (bordisms.comp (boundaryOps.post (boundaryOps.twist A) g)
        (bordisms.dag f)) y) := by
  unfold TracePairingData.tracePairing
  rw [bordisms.cyclic, gluing.post_comp, disjointUnion.dagger, ← disjointUnion.interchange, h.trace_pair_swap ht,
    ← gluing.post_comp, ← bordisms.assoc, bordisms.cyclic]

end SwapCoherence
end Wormholes.TracePairingData.BoundaryOps
