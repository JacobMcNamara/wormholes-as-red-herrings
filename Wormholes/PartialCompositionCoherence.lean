module

public import Wormholes.KetBoundaryIsos
public import Wormholes.BoundaryGluing
public import Wormholes.PartialCompositionNaturality

/-!
# Naturality of partial duality under gluing

First compose with bordisms on all three components. Naturality
of reassociation and the identification of conjugate boundaries
gives the desired formula. To leave one component unchanged,
factor off a short incoming cylinder. This avoids assuming an
identity bordism in Bord_𝓧.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData
universe h h' i
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}


namespace BoundaryOps.KetBoundaryIsos
variable {boundaryOps : BoundaryOps kets} (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (gluingData :
  boundaryOps.Gluing)

/-- Disjoint union of cylinders and naturality of three boundary identifications. All four equalities are between bordisms. -/
structure Coherent : Prop where
  cylinder : ∀ A B t, 0 < t → cylinders.cyl (disjointUnion.obj A B) t = disjointUnion.pair (cylinders.cyl A t)
    (cylinders.cyl B t)
  swap : ∀ {X A B C E} (f : bordisms.Hom A B) (g : bordisms.Hom C E) (x : bordisms.Hom X (disjointUnion.obj
    A C)),
    boundaryOps.post (boundaryOps.swap B E) (bordisms.comp (disjointUnion.pair f g) x) =
      bordisms.comp (disjointUnion.pair g f) (boundaryOps.post (boundaryOps.swap A C) x)
  assoc : ∀ {X A B C E Y W} (f : bordisms.Hom A B) (g : bordisms.Hom C E) (a : bordisms.Hom Y W)
      (x : bordisms.Hom X (disjointUnion.obj (disjointUnion.obj A C) Y)),
    boundaryOps.post (boundaryOps.assoc B E W) (bordisms.comp (disjointUnion.pair (disjointUnion.pair f g)
      a) x) =
      bordisms.comp (disjointUnion.pair f (disjointUnion.pair g a)) (boundaryOps.post (boundaryOps.assoc A
        C Y) x)
  conjugateKetBoundary_naturality : ∀ {X A B C E Y W} (f : bordisms.Hom A B) (g : bordisms.Hom C E)
    (a : bordisms.Hom Y W)
      (x : bordisms.Hom X (disjointUnion.obj A (disjointUnion.obj C (kets.bar W)))),
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident B) (ketBoundaryIsos.toConjugateKetBoundary Y E))
      (bordisms.comp (disjointUnion.pair f (disjointUnion.pair g (bordisms.dag (gluingData.conj a)))) x) =
      bordisms.comp (disjointUnion.pair f (bordisms.dag (gluingData.conj (disjointUnion.pair a (bordisms.dag
        (gluingData.conj g))))))
        (boundaryOps.post (boundaryOps.pair (boundaryOps.ident A) (ketBoundaryIsos.toConjugateKetBoundary W
          C)) x)

namespace Coherent

variable {ketBoundaryIsos gluingData} (h : ketBoundaryIsos.Coherent gluingData) {X Y A B C E : Obj}

include h

theorem dualizeRightOutput_comp (f : bordisms.Hom A B) (g : bordisms.Hom C E) (a : bordisms.Hom Y X)
    (x : bordisms.Hom X (disjointUnion.obj A C)) :
    ketBoundaryIsos.dualizeRightOutput Y B E (bordisms.comp (bordisms.comp (disjointUnion.pair f g) x) a) =
      bordisms.comp (bordisms.comp f (ketBoundaryIsos.dualizeRightOutput X A C x))
        (disjointUnion.pair a (bordisms.dag (gluingData.conj g))) := by
  apply (kets.ketBordism _ _).injective
  rw [← gluingData.slide, ketBoundaryIsos.dualizeRightOutput_apply, ketBoundaryIsos.dualizeRightOutput_apply,
    Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, ← gluingData.slide, h.assoc, h.conjugateKetBoundary_naturality]

theorem dualizeRightOutput_pair (g : bordisms.Hom C E) (x : bordisms.Hom X (disjointUnion.obj A C)) :
    ∃ z : bordisms.Hom (disjointUnion.obj X (kets.bar E)) A, ∀ B (f : bordisms.Hom A B),
      ketBoundaryIsos.dualizeRightOutput X B E (bordisms.comp (disjointUnion.pair f g) x) =
        bordisms.comp f z := by
  obtain ⟨s, hs, y, hy⟩ := cylinders.cut (bordisms.dag x)
  have hx : x = bordisms.comp (bordisms.dag y) (cylinders.cyl X s) := by
    have ht := congrArg bordisms.dag hy
    rw [bordisms.reverse, cylinders.self X s hs, bordisms.invol] at ht
    exact ht.symm
  refine ⟨bordisms.comp (ketBoundaryIsos.dualizeRightOutput X A C (bordisms.dag y))
    (disjointUnion.pair (cylinders.cyl X s) (bordisms.dag (gluingData.conj g))), ?_⟩
  intro B f
  rw [hx, ← bordisms.assoc, h.dualizeRightOutput_comp, bordisms.assoc]

theorem naturality : ketBoundaryIsos.partialComposition.Naturality cylinders where
  cyl_pair := h.cylinder
  dualizeRightOutput_pair := h.dualizeRightOutput_pair
  dualizeLeftOutput_pair := by
    intro X A B C f x
    obtain ⟨z, hz⟩ := h.dualizeRightOutput_pair f (boundaryOps.post (boundaryOps.swap A C) x)
    refine ⟨z, fun E g => ?_⟩
    change ketBoundaryIsos.dualizeLeftOutput X B E _ = _
    rw [ketBoundaryIsos.dualizeLeftOutput_apply, h.swap]
    exact hz E g

theorem gluing : ketBoundaryIsos.partialComposition.Gluing := h.naturality.gluing

end Coherent
end BoundaryOps.KetBoundaryIsos
end Wormholes.TracePairingData
