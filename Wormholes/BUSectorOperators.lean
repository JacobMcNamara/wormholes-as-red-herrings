module

public import Wormholes.BUSectorFunctor
public import Wormholes.BUEnd

/-!
# The μ-sector Hilbert space ℋ_X^μ and the action of morphisms

For a simple μ, the inner product of x,y ∶ μ → X is the scalar
x†y ∈ End(μ) = ℂ. This gives ℋ_X^μ = ⟨⟨μ | X⟩⟩, extending (7.56)
from B to arbitrary X ∈ 𝒞_BU. A morphism f ∶ X → Y acts by
x ↦ f ∘ x. For X = Y this gives its component in ℬ(ℋ_X^μ) in (7.57).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

/-- ℋ_X^μ = ⟨⟨μ | X⟩⟩ for μ = `sector sectors i`. -/
abbrev sectorHilbert (i : sectors.Index) (X : CBU.{w} bordisms partitionFunction traceFolds) :=
  (multiplicity (sector_simple.{w} sectors cylinders i) X).space

/-- The operator ℋ_X^μ → ℋ_Y^μ induced by f. -/
def sectorMap (i : sectors.Index) (f : X ⟶ Y) :
    sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y :=
  (sectorFunctor (sector_simple.{w} sectors cylinders i)).map f

theorem sectorMap_apply (i : sectors.Index) (f : X ⟶ Y) (x : sector sectors i ⟶ X) :
    sectorMap sectors cylinders i f x = x ≫ f := rfl

theorem sectorMap_id (i : sectors.Index) (X : CBU.{w} bordisms partitionFunction traceFolds) :
    sectorMap sectors cylinders i (𝟙 X) = ContinuousLinearMap.id ℂ _ :=
  (sectorFunctor (sector_simple.{w} sectors cylinders i)).map_id X

theorem sectorMap_comp (i : sectors.Index) (f : X ⟶ Y) (g : Y ⟶ V) :
    sectorMap sectors cylinders i (f ≫ g) = (sectorMap sectors cylinders i g).comp (sectorMap sectors cylinders
      i f) :=
  (sectorFunctor (sector_simple.{w} sectors cylinders i)).map_comp f g

theorem sectorMap_add (i : sectors.Index) (f g : X ⟶ Y) :
    sectorMap sectors cylinders i (f + g) = sectorMap sectors cylinders i f + sectorMap sectors cylinders i g :=
  (sectorFunctor (sector_simple.{w} sectors cylinders i)).map_add

theorem sectorMap_smul (i : sectors.Index) (c : ℂ) (f : X ⟶ Y) :
    sectorMap sectors cylinders i (c • f) = c • sectorMap sectors cylinders i f :=
  (sectorFunctor (sector_simple.{w} sectors cylinders i)).map_smul c f

theorem sectorMap_dagger (i : sectors.Index) (f : X ⟶ Y) :
    sectorMap sectors cylinders i (dagger f) = (sectorMap sectors cylinders i f).adjoint :=
  sectorFunctor_dagger (sector_simple.{w} sectors cylinders i) f

theorem sectorMap_norm_le (i : sectors.Index) (f : X ⟶ Y) : ‖sectorMap sectors cylinders i f‖ ≤ ‖f‖ :=
  sectorFunctor_norm_le (sector_simple.{w} sectors cylinders i) f

theorem sectorMap_ext {f g : X ⟶ Y} (h : ∀ i, sectorMap sectors cylinders i f =
    sectorMap sectors cylinders i g) : f = g :=
  sectorFunctor_ext sectors cylinders h

def sectorEnd (X : CBU.{w} bordisms partitionFunction traceFolds) (i : sectors.Index) :
    End X →⋆ₙₐ[ℂ] (sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i X) where
  toFun f := sectorMap sectors cylinders i f.asHom
  map_zero' := (sectorFunctor (sector_simple.{w} sectors cylinders i)).map_zero X X
  map_add' f g := sectorMap_add sectors cylinders i f.asHom g.asHom
  map_smul' c f := sectorMap_smul sectors cylinders i c f.asHom
  map_mul' f g := sectorMap_comp sectors cylinders i g.asHom f.asHom
  map_star' f := sectorMap_dagger sectors cylinders i f.asHom

theorem sectorEnd_ext (X : CBU.{w} bordisms partitionFunction traceFolds) (f g : End X)
    (h : ∀ i, sectorEnd sectors cylinders X i f = sectorEnd sectors cylinders X i g) : f = g :=
  End.ext (sectorMap_ext sectors cylinders h)

end Wormholes.TracePairingData.CBU
