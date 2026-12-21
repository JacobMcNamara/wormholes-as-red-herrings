module

public import Wormholes.BoundaryGeometry

/-!
# The isomorphism C ⊔ X̄ ≅ (X ⊔ C̄)̄ used in partial duality

First exchange C and X̄ by the symmetry. Identify C with its double
conjugate, then apply the tensorator of conjugation. We prove naturality
of this composite on disjoint unions of bordisms.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}

namespace BoundaryAction
variable (L : boundaryOps.BoundaryAction)

include L

/-- Simultaneous relabeling respects composition of the two identifications. -/
theorem simultaneous_comp {A B C E V W : Obj}
    (u : boundaryOps.Iso A B) (u' : boundaryOps.Iso B C) (v : boundaryOps.Iso E V) (v' : boundaryOps.Iso V W)
    (f : bordisms.Hom A E) :
    boundaryOps.post (boundaryOps.comp v' v) (boundaryOps.pre (boundaryOps.comp u' u) f) =
      boundaryOps.post v' (boundaryOps.pre u' (boundaryOps.post v (boundaryOps.pre u f))) := by
  rw [L.comp, L.pre_comp, L.post_pre v u']

/-- Independent simultaneous relabelings act on the two disjoint arrows. -/
theorem simultaneous_pair {A B C E V W X Y : Obj}
    (u : boundaryOps.Iso A B) (u' : boundaryOps.Iso C E) (v : boundaryOps.Iso V W) (v' : boundaryOps.Iso X Y)
    (f : bordisms.Hom A V) (g : bordisms.Hom C X) :
    boundaryOps.post (boundaryOps.pair v v') (boundaryOps.pre (boundaryOps.pair u u') (disjointUnion.pair f g)) =
      disjointUnion.pair (boundaryOps.post v (boundaryOps.pre u f)) (boundaryOps.post v' (boundaryOps.pre
        u' g)) := by
  rw [L.pre_pair, L.pair]

end BoundaryAction

namespace BoundaryGeometry
variable (boundaryGeometry : boundaryOps.BoundaryGeometry)

/-- The tensorator of conjugation and the identifications with double
conjugates are natural, and conjugation commutes with †. We specify
`toConjugateKetBoundary` by the composite above and deduce its naturality. -/
structure ConjugationLaws
    (conj : ∀ {A B}, bordisms.Hom A B → bordisms.Hom (kets.bar A) (kets.bar B)) where
  conjugationTensorator : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B))
    (kets.bar (disjointUnion.obj A B))
  monoidal : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (conjugationTensorator B V) (boundaryOps.pre (conjugationTensorator A C)
      (disjointUnion.pair (conj f) (conj g))) = conj (disjointUnion.pair f g)
  double : ∀ {A B} (f : bordisms.Hom A B),
    boundaryOps.post (boundaryOps.double B) (boundaryOps.pre (boundaryOps.double A) f) = conj (conj f)
  dagger : ∀ {A B} (f : bordisms.Hom A B), conj (bordisms.dag f) = bordisms.dag (conj f)
  toConjugateKetBoundary : ∀ A C, boundaryGeometry.toConjugateKetBoundary A C =
    boundaryOps.comp (conjugationTensorator A (kets.bar C))
      (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident (kets.bar A)) (boundaryOps.double C))
        (boundaryOps.swap C (kets.bar A)))

namespace ConjugationLaws
variable {boundaryGeometry} {conj : ∀ {A B}, bordisms.Hom A B → bordisms.Hom (kets.bar A) (kets.bar B)}
  (h : boundaryGeometry.ConjugationLaws conj)

include h in
/-- Naturality of C ⊔ X̄ ≅ (X ⊔ C̄)̄ on a pair of bordisms. -/
theorem toConjugateKetBoundary_naturality {A B Y W : Obj} (g : bordisms.Hom A B) (a : bordisms.Hom Y W) :
    boundaryOps.post (boundaryGeometry.toConjugateKetBoundary Y B)
      (boundaryOps.pre (boundaryGeometry.toConjugateKetBoundary W A) (disjointUnion.pair g (bordisms.dag
      (conj a)))) =
      bordisms.dag (conj (disjointUnion.pair a (bordisms.dag (conj g)))) := by
  calc
    _ = conj (disjointUnion.pair (bordisms.dag a) (conj g)) := by
      rw [h.toConjugateKetBoundary, h.toConjugateKetBoundary, boundaryGeometry.action.simultaneous_comp,
        boundaryGeometry.action.simultaneous_comp,
        boundaryGeometry.swap, boundaryGeometry.action.simultaneous_pair, boundaryGeometry.action.pre_ident,
          boundaryGeometry.action.ident,
        h.double, ← h.dagger, h.monoidal]
    _ = _ := by rw [← h.dagger, disjointUnion.dagger, bordisms.invol]

/-- Specialize conjugation covariance to the conjugation of a gluing system. -/
theorem conjugateKetBoundaryNatural {gluing : boundaryOps.Gluing} (h : boundaryGeometry.ConjugationLaws
    gluing.conj) :
    boundaryGeometry.ketBoundaryIsos.ConjugateKetBoundaryNatural gluing := by
  intro A B Y W g a
  exact h.toConjugateKetBoundary_naturality g a

end ConjugationLaws
end BoundaryGeometry
end Wormholes.TracePairingData.BoundaryOps
