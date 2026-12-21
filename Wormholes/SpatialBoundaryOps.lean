module

public import Wormholes.SpatialComponentIdentifications
public import Wormholes.SpatialTwist
public import Wormholes.BoundaryPermutationLiftBase

/-!
# Boundary isomorphisms, postcomposition and θ

When the spatial manifolds are finite disjoint unions, the symmetry,
associator and unit isomorphisms are the usual ones for disjoint
union. The action on isomorphisms X ≅ Aᵢ detects all these maps,
including any internal automorphisms of individual components.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open Filter
open scoped Topology

open CategoryTheory TracePairingData

universe w u v

variable {C : Type u} [Category.{v} C] {Closed : Type*}
  [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed (Boundary.{w} C)} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  (kets : KetBordisms spatial disjointUnion cylinders) (he : spatial.empty = empty C) (hs : disjointUnion.obj =
    sum)
  (post : ∀ {X A B}, ComponentwiseIso A B → bordisms.Hom X A → bordisms.Hom X B)
  (θ : 𝟭 C ≅ 𝟭 C) (d : ∀ A, ComponentwiseIso A (kets.bar (kets.bar A)))

def operations : BoundaryOps kets where
  Iso := ComponentwiseIso
  post := post
  ident := ident
  comp := comp
  pair := pairAt hs
  unitL := unitLAt he hs
  unitR := unitRAt he hs
  assoc := assocAt hs
  reassoc := reassocAt hs
  swap := swapAt hs
  twist := twist θ
  double := d

def componentIsoAction : (operations kets he hs post θ d).FaithfulCarrier where
  carrier := ComponentIso
  empty := by
    change IsEmpty (ComponentIso spatial.empty)
    rw [he]
    exact emptyComponentIso C
  tensor := splitAt hs
  map := carry
  faithful := fun h => carry_injective h
  ident := carry_ident
  comp := carry_comp
  pair := carry_pairAt hs
  unitL := carry_unitLAt he hs
  unitR := carry_unitRAt he hs
  assoc := carry_assocAt hs
  reassoc := carry_reassocAt hs
  swap := carry_swapAt hs

local notation "P" => operations kets he hs post θ d

theorem operations_twist_invol (h : ∀ X, θ.app X ≪≫ θ.app X = Iso.refl X)
    (A : Boundary.{w} C) : (P).comp ((P).twist A) ((P).twist A) = (P).ident A :=
  twist_invol θ h A

theorem twist_pairAt {s : Boundary.{w} C → Boundary.{w} C → Boundary.{w} C}
    (h : s = sum) (A B : Boundary.{w} C) :
    twist θ (s A B) = pairAt h (twist θ A) (twist θ B) := by
  subst s
  exact twist_pair θ A B

theorem operations_twist_pair (A B : Boundary.{w} C) :
    (P).twist (disjointUnion.obj A B) = (P).pair ((P).twist A) ((P).twist B) :=
  twist_pairAt θ hs A B

theorem operations_twist_natural {A B : Boundary.{w} C} (f : ComponentwiseIso A B) :
    (P).comp ((P).twist B) f = (P).comp f ((P).twist A) :=
  twist_natural θ f

end Wormholes.Spatial.Boundary
