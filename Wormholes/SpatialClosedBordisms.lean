module

public import Wormholes.SpatialGluing
public import Wormholes.SpatialBordismUnion
public import Wormholes.SpatialOutwardDagger

/-!
# Closed manifolds as bordisms ∅ ⟶ ∅

In the description of N : A ⟶ B by its outgoing boundary B ⊔ A^∨
in (3.10), a closed manifold has boundary ∅ ⊔ ∅^∨. There is at
most one identification with this boundary. Two representatives
therefore give the same bordism precisely when the manifolds are
isomorphic. The dagger of a closed manifold is its conjugate.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory

universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}

/-- The boundary ∅ ⊔ ∅^∨ of a representative of a closed bordism. -/
abbrev closedBoundary (hermitianData : Boundary.HermitianData Component) : Boundary.{w} Component :=
  (Boundary.empty Component).sum (hermitianData.dual (Boundary.empty Component))

theorem closedBoundaryIso_eq {A : Boundary.{w} Component} (p q : closedBoundary hermitianData ⟶ A) : p = q := by
  apply Boundary.determined_by_origins
  rintro (i | i) <;> exact PEmpty.elim i

theorem closed_present_iff {M N : RegionIndex} (p : closedBoundary hermitianData ⟶ boundaryFunctor.obj M)
    (q : closedBoundary hermitianData ⟶ boundaryFunctor.obj N) :
    present M p = present N q ↔ Nonempty (M ⟶ N) := by
  rw [present_eq]
  exact ⟨fun ⟨f,_⟩ => ⟨f⟩,fun ⟨f⟩ => ⟨f,closedBoundaryIso_eq _ _⟩⟩

variable {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar)}

theorem closed_dagger_iff {M N : RegionIndex} (p : closedBoundary hermitianData ⟶ boundaryFunctor.obj M)
    (q : closedBoundary hermitianData ⟶ boundaryFunctor.obj N) :
    present N q = dagger hermitianData hermitianLaws regionConjugation (present M p) ↔ Nonempty (N ⟶
      regionConjugation.functor.obj M) := by
  rw [dagger_eq, regionConjugation.conj_present, relabelBoundary_present]
  exact closed_present_iff q _

end Wormholes.Spatial.Germ.Outward
