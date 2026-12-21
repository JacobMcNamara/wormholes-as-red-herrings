module

public import Wormholes.SpatialComponentIsosMonoidal

/-!
# Identifying components with specified choices of ∅ and ⊔

Use the given equalities with the empty family and the sum of
two families to describe the structural isomorphisms componentwise.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory
universe w u v
variable {C : Type u} [Category.{v} C] {e : Boundary.{w} C}
  {s : Boundary.{w} C → Boundary.{w} C → Boundary.{w} C}
  (he : e = empty C) (hs : s = sum)

def splitAt (A B : Boundary.{w} C) : (s A B).ComponentIso ≃ A.ComponentIso ⊕ B.ComponentIso := by
  subst s
  exact split A B

def pairAt {A B D E : Boundary.{w} C} (f : ComponentwiseIso A B) (g : ComponentwiseIso D E) :
    ComponentwiseIso (s A D) (s B E) := by
  subst s
  exact pair f g

def unitLAt (A : Boundary.{w} C) : ComponentwiseIso A (s e A) := by
  subst s e
  exact unitL A

def unitRAt (A : Boundary.{w} C) : ComponentwiseIso A (s A e) := by
  subst s e
  exact unitR A

def assocAt (A B D : Boundary.{w} C) : ComponentwiseIso (s (s A B) D) (s A (s B D)) := by
  subst s
  exact assoc A B D

def reassocAt (A B D : Boundary.{w} C) : ComponentwiseIso (s A (s B D)) (s (s A B) D) := by
  subst s
  exact reassoc A B D

def swapAt (A B : Boundary.{w} C) : ComponentwiseIso (s A B) (s B A) := by
  subst s
  exact swap A B

theorem carry_pairAt {A B D E : Boundary.{w} C} (f : ComponentwiseIso A B) (g : ComponentwiseIso D E)
    (x : A.ComponentIso ⊕ D.ComponentIso) :
    carry (pairAt hs f g) ((splitAt hs A D).symm x) =
      (splitAt hs B E).symm (Sum.map (carry f) (carry g) x) := by
  subst s
  exact carry_pair f g x

theorem carry_unitLAt (A : Boundary.{w} C) (x : A.ComponentIso) :
    carry (unitLAt he hs A) x = (splitAt hs e A).symm (Sum.inr x) := by
  subst s e
  exact carry_unitL A x

theorem carry_unitRAt (A : Boundary.{w} C) (x : A.ComponentIso) :
    carry (unitRAt he hs A) x = (splitAt hs A e).symm (Sum.inl x) := by
  subst s e
  exact carry_unitR A x

theorem carry_assocAt (A B D : Boundary.{w} C) (z : (A.ComponentIso ⊕ B.ComponentIso) ⊕ D.ComponentIso) :
    carry (assocAt hs A B D)
        ((splitAt hs (s A B) D).symm (Sum.map (splitAt hs A B).symm id z)) =
      (splitAt hs A (s B D)).symm
        (Sum.map id (splitAt hs B D).symm ((Equiv.sumAssoc _ _ _) z)) := by
  subst s
  exact carry_assoc A B D z

theorem carry_reassocAt (A B D : Boundary.{w} C) (z : A.ComponentIso ⊕ (B.ComponentIso ⊕ D.ComponentIso)) :
    carry (reassocAt hs A B D)
        ((splitAt hs A (s B D)).symm (Sum.map id (splitAt hs B D).symm z)) =
      (splitAt hs (s A B) D).symm
        (Sum.map (splitAt hs A B).symm id ((Equiv.sumAssoc _ _ _).symm z)) := by
  subst s
  exact carry_reassoc A B D z

theorem carry_swapAt (A B : Boundary.{w} C) (z : A.ComponentIso ⊕ B.ComponentIso) :
    carry (swapAt hs A B) ((splitAt hs A B).symm z) = (splitAt hs B A).symm z.swap := by
  subst s
  exact carry_swap A B z

end Wormholes.Spatial.Boundary
