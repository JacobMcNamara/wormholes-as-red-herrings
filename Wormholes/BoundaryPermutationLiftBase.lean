module

public import Wormholes.BoundaryOps

/-!
# A faithful action of unitary isomorphisms on sets

For a disjoint union take the disjoint sum of the sets. In
SpatialBoundaryOps the set for A consists of isomorphisms X ≅ Aᵢ
to its connected components. Postcomposition then detects even an
automorphism acting trivially on the points of A.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

universe v

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders}

/-- An action detecting equality of unitary isomorphisms, with
the usual bijections for disjoint union. -/
structure FaithfulCarrier (boundaryOps : BoundaryOps kets) where
  carrier : Obj → Type v
  empty : IsEmpty (carrier spatial.empty)
  tensor : ∀ A B, carrier (disjointUnion.obj A B) ≃ carrier A ⊕ carrier B
  map : ∀ {A B}, boundaryOps.Iso A B → carrier A ≃ carrier B
  faithful : ∀ {A B}, Function.Injective (map (A := A) (B := B))
  ident : ∀ A x, map (boundaryOps.ident A) x = x
  comp : ∀ {A B C} (u : boundaryOps.Iso B C) (w : boundaryOps.Iso A B) x,
    map (boundaryOps.comp u w) x = map u (map w x)
  pair : ∀ {A B C E} (u : boundaryOps.Iso A B) (w : boundaryOps.Iso C E) z,
    map (boundaryOps.pair u w) ((tensor A C).symm z) =
      (tensor B E).symm (Sum.map (map u) (map w) z)
  unitL : ∀ A x, map (boundaryOps.unitL A) x = (tensor spatial.empty A).symm (Sum.inr x)
  unitR : ∀ A x, map (boundaryOps.unitR A) x = (tensor A spatial.empty).symm (Sum.inl x)
  assoc : ∀ A B C (z : (carrier A ⊕ carrier B) ⊕ carrier C),
    map (boundaryOps.assoc A B C)
        ((tensor (disjointUnion.obj A B) C).symm (Sum.map (tensor A B).symm id z)) =
      (tensor A (disjointUnion.obj B C)).symm
        (Sum.map id (tensor B C).symm ((Equiv.sumAssoc _ _ _) z))
  reassoc : ∀ A B C (z : carrier A ⊕ (carrier B ⊕ carrier C)),
    map (boundaryOps.reassoc A B C)
        ((tensor A (disjointUnion.obj B C)).symm (Sum.map id (tensor B C).symm z)) =
      (tensor (disjointUnion.obj A B) C).symm
        (Sum.map (tensor A B).symm id ((Equiv.sumAssoc _ _ _).symm z))
  swap : ∀ A B z, map (boundaryOps.swap A B) ((tensor A B).symm z) =
    (tensor B A).symm z.swap

namespace FaithfulCarrier

variable {boundaryOps : BoundaryOps kets} (K : FaithfulCarrier.{v} boundaryOps)

instance emptyCarrier : IsEmpty (K.carrier spatial.empty) := K.empty

/-- Unitary isomorphisms are equal if they act identically. -/
theorem ext {A B : Obj} {u w : boundaryOps.Iso A B}
    (h : ∀ x, K.map u x = K.map w x) : u = w :=
  K.faithful (Equiv.ext h)

@[simp] theorem pair_inl {A B C E : Obj} (u : boundaryOps.Iso A B) (w : boundaryOps.Iso C E)
    (x : K.carrier A) :
    K.map (boundaryOps.pair u w) ((K.tensor A C).symm (Sum.inl x)) =
      (K.tensor B E).symm (Sum.inl (K.map u x)) := K.pair u w (Sum.inl x)

@[simp] theorem pair_inr {A B C E : Obj} (u : boundaryOps.Iso A B) (w : boundaryOps.Iso C E)
    (x : K.carrier C) :
    K.map (boundaryOps.pair u w) ((K.tensor A C).symm (Sum.inr x)) =
      (K.tensor B E).symm (Sum.inr (K.map w x)) := K.pair u w (Sum.inr x)

@[simp] theorem assoc_left (A B C : Obj) (x : K.carrier A) :
    K.map (boundaryOps.assoc A B C)
        ((K.tensor (disjointUnion.obj A B) C).symm (Sum.inl ((K.tensor A B).symm (Sum.inl x)))) =
      (K.tensor A (disjointUnion.obj B C)).symm (Sum.inl x) := K.assoc A B C (Sum.inl (Sum.inl x))

@[simp] theorem assoc_middle (A B C : Obj) (x : K.carrier B) :
    K.map (boundaryOps.assoc A B C)
        ((K.tensor (disjointUnion.obj A B) C).symm (Sum.inl ((K.tensor A B).symm (Sum.inr x)))) =
      (K.tensor A (disjointUnion.obj B C)).symm
        (Sum.inr ((K.tensor B C).symm (Sum.inl x))) := K.assoc A B C (Sum.inl (Sum.inr x))

@[simp] theorem assoc_right (A B C : Obj) (x : K.carrier C) :
    K.map (boundaryOps.assoc A B C) ((K.tensor (disjointUnion.obj A B) C).symm (Sum.inr x)) =
      (K.tensor A (disjointUnion.obj B C)).symm
        (Sum.inr ((K.tensor B C).symm (Sum.inr x))) := K.assoc A B C (Sum.inr x)

@[simp] theorem reassoc_left (A B C : Obj) (x : K.carrier A) :
    K.map (boundaryOps.reassoc A B C) ((K.tensor A (disjointUnion.obj B C)).symm (Sum.inl x)) =
      (K.tensor (disjointUnion.obj A B) C).symm
        (Sum.inl ((K.tensor A B).symm (Sum.inl x))) := K.reassoc A B C (Sum.inl x)

@[simp] theorem reassoc_middle (A B C : Obj) (x : K.carrier B) :
    K.map (boundaryOps.reassoc A B C)
        ((K.tensor A (disjointUnion.obj B C)).symm (Sum.inr ((K.tensor B C).symm (Sum.inl x)))) =
      (K.tensor (disjointUnion.obj A B) C).symm
        (Sum.inl ((K.tensor A B).symm (Sum.inr x))) := K.reassoc A B C (Sum.inr (Sum.inl x))

@[simp] theorem reassoc_right (A B C : Obj) (x : K.carrier C) :
    K.map (boundaryOps.reassoc A B C)
        ((K.tensor A (disjointUnion.obj B C)).symm (Sum.inr ((K.tensor B C).symm (Sum.inr x)))) =
      (K.tensor (disjointUnion.obj A B) C).symm (Sum.inr x) := K.reassoc A B C (Sum.inr (Sum.inr x))

@[simp] theorem swap_inl (A B : Obj) (x : K.carrier A) :
    K.map (boundaryOps.swap A B) ((K.tensor A B).symm (Sum.inl x)) =
      (K.tensor B A).symm (Sum.inr x) := K.swap A B (Sum.inl x)

@[simp] theorem swap_inr (A B : Obj) (x : K.carrier B) :
    K.map (boundaryOps.swap A B) ((K.tensor A B).symm (Sum.inr x)) =
      (K.tensor B A).symm (Sum.inl x) := K.swap A B (Sum.inr x)

end FaithfulCarrier
end Wormholes.TracePairingData.BoundaryOps
