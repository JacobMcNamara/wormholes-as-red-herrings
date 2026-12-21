module

public import Wormholes.BUKetFunctor
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The ket functor is left adjoint to the sector functor

Maps from a Hilbert coefficient object correspond naturally to bounded
operators into that sector's multiplicity. The unit is the identification
of the coefficient with its multiplicity, and the counit lifts the
identity operator of the multiplicity space.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

-- Use the same underlying quiver as the adjunction interface.
attribute [local instance high] CategoryStruct.toQuiver

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{max v r t} bordisms partitionFunction traceFolds} {K L : HilbertObject.{max v r t}}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) (i : sectors.Index)

/-- Naturality in the Hilbert coefficient, stated on the inverse hom equivalence. -/
theorem ketLift_precomp (T : K.space →L[ℂ] L.space) (A : L.space →L[ℂ] sectorHilbert sectors cylinders i X) :
    ketLift sectors cylinders i (A.comp T) = ketMap sectors cylinders i T ≫ ketLift sectors cylinders i A := by
  apply ket_ext sectors cylinders i
  intro x
  rw [sectorMap_comp, ContinuousLinearMap.comp_apply, ketMap_apply, ketLift_apply, ketLift_apply]
  rfl

/-- Naturality of coefficient extraction in the target object. -/
theorem ketHom_postcomp (f : ketObj sectors i K ⟶ X) (g : X ⟶ Y) :
    sectorMap sectors cylinders i (f ≫ g) ∘L (ketEquiv sectors cylinders i K : K.space →L[ℂ] sectorHilbert
      sectors cylinders i (ketObj sectors i K)) =
      sectorMap sectors cylinders i g ∘L (sectorMap sectors cylinders i f ∘L
        (ketEquiv sectors cylinders i K : K.space →L[ℂ] sectorHilbert sectors cylinders i (ketObj sectors i
          K))) := by
  rw [sectorMap_comp]
  rfl

/-- Choose a single universe containing both coefficient and multiplicity spaces. -/
abbrev ketLeft : HilbertObject.{max v r t} ⥤ CBU.{max v r t} bordisms partitionFunction traceFolds :=
  ketFunctor sectors cylinders i

abbrev ketRight : CBU.{max v r t} bordisms partitionFunction traceFolds ⥤ HilbertObject.{max v r t} :=
  sectorFunctor (sector_simple sectors cylinders i)

def ketAdjEquiv (K : HilbertObject.{max v r t}) (X : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    ((ketLeft.{t} sectors cylinders i).obj K ⟶ X) ≃ (K ⟶ (ketRight.{t} sectors cylinders i).obj X) := by
  unfold ketLeft ketRight ketFunctor sectorFunctor
  dsimp only
  unfold multiplicity
  exact (ketHomEquiv sectors cylinders i K X).symm.toEquiv

def ketAdjunctionCore :
    Adjunction.CoreHomEquiv (ketLeft.{t} sectors cylinders i) (ketRight.{t} sectors cylinders i) where
  homEquiv := ketAdjEquiv.{t} sectors cylinders i
  homEquiv_naturality_left_symm {K L X} f g :=
    ketLift_precomp.{t} sectors cylinders i (K := K) (L := L) (X := X) f g
  homEquiv_naturality_right {K X Y} f g :=
    ketHom_postcomp.{t} sectors cylinders i (K := K) (X := X) (Y := Y) f g

/-- Hilbert coefficients in sector i are left adjoint to taking its multiplicity. -/
def ketAdjunction : ketLeft.{t} sectors cylinders i ⊣ ketRight.{t} sectors cylinders i :=
  Adjunction.mkOfHomEquiv (ketAdjunctionCore.{t} sectors cylinders i)

theorem ketAdjunction_homEquiv (K : HilbertObject.{max v r t}) (X : CBU.{max v r t} bordisms partitionFunction
    traceFolds) :
    (ketAdjunction.{t} sectors cylinders i).homEquiv K X = ketAdjEquiv.{t} sectors cylinders i K X := by
  rw [ketAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end Wormholes.TracePairingData.CBU
