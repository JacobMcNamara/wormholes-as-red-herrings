module

public import Wormholes.BUHilbertPairTransport
public import SuperHilbert.UnitaryRepEquivalence
public import WStar.MonoidalTransport

/-!
# The concrete super Hilbert tensor product on a category of representations
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti SuperHilbert
namespace Wormholes

universe h
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 60000

/-- A concrete description of a symmetric tensor functor into continuous
unitary representations. The completed Hilbert tensor unitaries are
specified via total inner-product preserving pure tensors. In particular
the grading and the signs are fixed by the chosen central element. -/
structure RepresentationTensor (F : C ⥤ UnitaryRep.{h} Γ) (z : Γ) (hz : z * z = 1) where
  central : ∀ g, z * g = g * z
  unit : ℂ ≃ₗᵢ[ℂ] (F.obj (𝟙_ C)).space
  pair : ∀ X Y, HilbertPair (F.obj X).space (F.obj Y).space (F.obj (X ⊗ Y)).space
  trivial : ∀ g, (F.obj (𝟙_ C)).ρ g (unit 1) = unit 1
  diagonal : ∀ X Y g x y,
    (F.obj (X ⊗ Y)).ρ g ((pair X Y).pure x y) =
      (pair X Y).pure ((F.obj X).ρ g x) ((F.obj Y).ρ g y)
  natural : ∀ {X Y X' Y'} (f : X ⟶ X') (g : Y ⟶ Y') x y,
    (F.map (f ⊗ₘ g)).val ((pair X Y).pure x y) =
      (pair X' Y').pure ((F.map f).val x) ((F.map g).val y)
  left : ∀ X x, (F.map (λ_ X).inv).val x = (pair (𝟙_ C) X).pure (unit 1) x
  right : ∀ X x, (F.map (ρ_ X).inv).val x = (pair X (𝟙_ C)).pure x (unit 1)
  assoc : ∀ X Y W x y w, (F.map (α_ X Y W).hom).val
      ((pair (X ⊗ Y) W).pure ((pair X Y).pure x y) w) =
    (pair X (Y ⊗ W)).pure x ((pair Y W).pure y w)
  swap : ∀ X Y (p q : Bool) x y,
    ((F.obj X).grading z hz).Homogeneous p x → ((F.obj Y).grading z hz).Homogeneous q y →
      (F.map (β_ X Y).hom).val ((pair X Y).pure x y) =
        (if p && q then (-1 : ℂ) else 1) • (pair Y X).pure y x

namespace RepresentationTensor

variable {F : C ⥤ UnitaryRep.{h} Γ} {z : Γ} {hz : z * z = 1} (d : RepresentationTensor F z hz)

def tensorator (X Y : C) :
    HilbertTensor (F.obj X).space (F.obj Y).space ≃ₗᵢ[ℂ] (F.obj (X ⊗ Y)).space :=
  (d.pair X Y).toUnitary

theorem tensorator_pure (X Y : C) (x y) :
    d.tensorator X Y (HilbertTensor.pure x y) = (d.pair X Y).pure x y :=
  HilbertPair.toUnitary_pure _ _ _

theorem even (X Y : C) (x y) :
    ((F.obj (X ⊗ Y)).grading z hz).parity ((d.pair X Y).pure x y) =
      (d.pair X Y).pure (((F.obj X).grading z hz).parity x)
        (((F.obj Y).grading z hz).parity y) :=
  d.diagonal X Y z x y

end RepresentationTensor
end Wormholes
