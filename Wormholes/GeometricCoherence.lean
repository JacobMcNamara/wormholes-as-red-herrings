module

public import Wormholes.BoundaryPermutationLiftBase
public import Wormholes.SourcePentagon
public import Wormholes.SourceHexagon

/-!
# Geometric coherence detected by faithful boundary carriers

The carriers may retain frame and source data. No assertion is made that
the underlying manifold points detect every boundary automorphism.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}

namespace FaithfulCarrier
variable (C : boundaryOps.FaithfulCarrier)

include C

/-- Identity after a boundary isomorphism. -/
theorem ident_comp {A B : Obj} (u : boundaryOps.Iso A B) : boundaryOps.comp (boundaryOps.ident B) u = u := by
  apply C.faithful
  ext x
  simp only [C.comp, C.ident]

/-- Identity before a boundary isomorphism. -/
theorem comp_ident {A B : Obj} (u : boundaryOps.Iso A B) : boundaryOps.comp u (boundaryOps.ident A) = u := by
  apply C.faithful
  ext x
  simp only [C.comp, C.ident]

/-- Composition of boundary isomorphisms is associative. -/
theorem comp_assoc {A B E V : Obj} (u : boundaryOps.Iso E V) (v : boundaryOps.Iso B E)
    (w : boundaryOps.Iso A B) :
    boundaryOps.comp (boundaryOps.comp u v) w = boundaryOps.comp u (boundaryOps.comp v w) := by
  apply C.faithful
  ext x
  simp only [C.comp]

/-- Pairing identity identifications gives the identity on the disjoint union. -/
theorem pair_ident (A B : Obj) :
    boundaryOps.pair (boundaryOps.ident A) (boundaryOps.ident B) = boundaryOps.ident (disjointUnion.obj A
      B) := by
  apply C.ext
  intro x
  obtain ⟨x | x, rfl⟩ := (C.tensor A B).symm.surjective x <;> simp [C.ident]

/-- Pairing is functorial in both variables. -/
theorem pair_comp {A B E V W X : Obj}
    (u : boundaryOps.Iso B E) (v : boundaryOps.Iso A B) (w : boundaryOps.Iso W X) (z : boundaryOps.Iso V W) :
    boundaryOps.pair (boundaryOps.comp u v) (boundaryOps.comp w z) = boundaryOps.comp (boundaryOps.pair u w)
      (boundaryOps.pair v z) := by
  apply C.ext
  intro x
  obtain ⟨x | x, rfl⟩ := (C.tensor A V).symm.surjective x <;> simp [C.comp]

/-- Swapping twice restores the original boundary identification. -/
theorem swap_invol (A B : Obj) :
    boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident (disjointUnion.obj A
      B) := by
  apply C.ext
  intro x
  obtain ⟨x | x, rfl⟩ := (C.tensor A B).symm.surjective x <;> simp [C.comp, C.ident]

/-- Reassociation followed by association is the identity. -/
theorem assoc_reassoc (A B E : Obj) :
    boundaryOps.comp (boundaryOps.assoc A B E) (boundaryOps.reassoc A B E) = boundaryOps.ident
      (disjointUnion.obj A (disjointUnion.obj B E)) := by
  apply C.ext
  intro x
  obtain ⟨x | x, rfl⟩ := (C.tensor A (disjointUnion.obj B E)).symm.surjective x
  · simp [C.comp, C.ident]
  · obtain ⟨x | x, rfl⟩ := (C.tensor B E).symm.surjective x <;> simp [C.comp, C.ident]

/-- Association followed by reassociation is the identity. -/
theorem reassoc_assoc (A B E : Obj) :
    boundaryOps.comp (boundaryOps.reassoc A B E) (boundaryOps.assoc A B E) = boundaryOps.ident
      (disjointUnion.obj (disjointUnion.obj A B) E) := by
  apply C.ext
  intro x
  obtain ⟨x | x, rfl⟩ := (C.tensor (disjointUnion.obj A B) E).symm.surjective x
  · obtain ⟨x | x, rfl⟩ := (C.tensor A B).symm.surjective x <;> simp [C.comp, C.ident]
  · simp [C.comp, C.ident]

/-- Association is natural in three boundary identifications. -/
theorem assoc_natural {A B E V W X : Obj}
    (u : boundaryOps.Iso A B) (v : boundaryOps.Iso E V) (w : boundaryOps.Iso W X) :
    boundaryOps.comp (boundaryOps.assoc B V X) (boundaryOps.pair (boundaryOps.pair u v) w) =
      boundaryOps.comp (boundaryOps.pair u (boundaryOps.pair v w)) (boundaryOps.assoc A E W) := by
  apply C.ext
  intro x
  obtain ⟨x | x, rfl⟩ := (C.tensor (disjointUnion.obj A E) W).symm.surjective x
  · obtain ⟨x | x, rfl⟩ := (C.tensor A E).symm.surjective x <;> simp [C.comp]
  · simp [C.comp]

/-- Exchange is natural in both boundary identifications. -/
theorem swap_natural {A B E V : Obj} (u : boundaryOps.Iso A B) (v : boundaryOps.Iso E V) :
    boundaryOps.comp (boundaryOps.swap B V) (boundaryOps.pair u v) = boundaryOps.comp (boundaryOps.pair v u)
      (boundaryOps.swap A E) := by
  apply C.ext
  intro x
  obtain ⟨x | x, rfl⟩ := (C.tensor A E).symm.surjective x <;> simp [C.comp]

/-- The left empty-boundary insertion is natural. -/
theorem unitL_natural {A B : Obj} (u : boundaryOps.Iso A B) :
    boundaryOps.comp (boundaryOps.unitL B) u = boundaryOps.comp (boundaryOps.pair (boundaryOps.ident
      spatial.empty) u) (boundaryOps.unitL A) := by
  apply C.ext
  intro x
  simp [C.comp, C.unitL]

/-- The right empty-boundary insertion is natural. -/
theorem unitR_natural {A B : Obj} (u : boundaryOps.Iso A B) :
    boundaryOps.comp (boundaryOps.unitR B) u = boundaryOps.comp (boundaryOps.pair u (boundaryOps.ident
      spatial.empty)) (boundaryOps.unitR A) := by
  apply C.ext
  intro x
  simp [C.comp, C.unitR]

/-- The ordinary associativity pentagon is an identity on every carrier summand. -/
theorem pentagon : boundaryOps.Pentagon := by
  intro A B E V
  apply C.ext
  intro x
  obtain ⟨x | x, rfl⟩ := (C.tensor (disjointUnion.obj (disjointUnion.obj A B) E) V).symm.surjective x
  · obtain ⟨x | x, rfl⟩ := (C.tensor (disjointUnion.obj A B) E).symm.surjective x
    · obtain ⟨x | x, rfl⟩ := (C.tensor A B).symm.surjective x <;> simp [C.comp, C.ident]
    · simp [C.comp]
  · simp [C.comp, C.ident]

/-- The ordinary symmetry hexagon follows from the canonical sum interchange. -/
theorem hexagon : boundaryOps.Hexagon := by
  intro A B E
  apply C.ext
  intro x
  obtain ⟨x | x, rfl⟩ := (C.tensor (disjointUnion.obj A B) E).symm.surjective x
  · obtain ⟨x | x, rfl⟩ := (C.tensor A B).symm.surjective x <;> simp [C.comp, C.ident]
  · simp [C.comp]

/-- Inserting the empty boundary in any position commutes with association. -/
theorem triangles : boundaryOps.Triangles where
  left A B := by
    apply C.ext
    intro x
    obtain ⟨x | x, rfl⟩ := (C.tensor A B).symm.surjective x <;>
      simp [C.comp, C.ident, C.unitL]
  middle A B := by
    apply C.ext
    intro x
    obtain ⟨x | x, rfl⟩ := (C.tensor A B).symm.surjective x <;>
      simp [C.comp, C.ident, C.unitL, C.unitR]
  right A B := by
    apply C.ext
    intro x
    obtain ⟨x | x, rfl⟩ := (C.tensor A B).symm.surjective x <;>
      simp [C.comp, C.ident, C.unitR]

end FaithfulCarrier
end Wormholes.TracePairingData.BoundaryOps
