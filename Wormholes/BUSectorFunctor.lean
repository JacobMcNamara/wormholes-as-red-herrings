module

public import Wormholes.BUSectorHilbert
public import Wormholes.BUSectorIndex
public import Wormholes.QFTOnImages

/-!
# The Hilbert-space valued sector functors

For a simple object μ the multiplicity space is the actual Hom(μ, X).
Postcomposition acts on these Hilbert spaces by bounded operators. The
adjoint is induced by the dagger. All sectors together separate morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {μ X Y : CBU.{w} bordisms partitionFunction traceFolds}

def multiplicity (h : IsSector μ) (X : CBU.{w} bordisms partitionFunction traceFolds) : HilbertObject :=
  @HilbertObject.mk (μ ⟶ X) (homNormedAddCommGroup μ X) (sectorInner h X) (homCompleteSpace μ X)

/-- The functor denoted by the bra of a simple object in Section 7. -/
def sectorFunctor (h : IsSector μ) : CBU.{w} bordisms partitionFunction traceFolds ⥤ HilbertObject where
  obj := multiplicity h
  map f := postcompCLM (X := μ) f
  map_id _ := ContinuousLinearMap.ext fun x => Category.comp_id x
  map_comp f g := ContinuousLinearMap.ext fun x => (Category.assoc x f g).symm

instance sectorFunctor_additive (h : IsSector μ) : (sectorFunctor h).Additive where
  map_add := by
    intro X Y f g
    apply ContinuousLinearMap.ext
    intro x
    exact Preadditive.comp_add _ _ _ x f g

instance sectorFunctor_linear (h : IsSector μ) : Functor.Linear ℂ (sectorFunctor h) where
  map_smul := by
    intro X Y f c
    apply ContinuousLinearMap.ext
    intro x
    exact Linear.comp_smul _ _ _ x c f

theorem sectorFunctor_dagger (h : IsSector μ) (f : X ⟶ Y) :
    (sectorFunctor h).map (dagger f) = HilbertObject.dagger ((sectorFunctor h).map f) := by
  let := sectorInner h X
  let := sectorInner h Y
  change postcompCLM (X := μ) (dagger f) = (postcompCLM (X := μ) f).adjoint
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  change sectorGram h (x ≫ dagger f) y = sectorGram h x (y ≫ f)
  apply smul_left_injective ℂ h.1
  change sectorGram h (x ≫ dagger f) y • 𝟙 μ = sectorGram h x (y ≫ f) • 𝟙 μ
  rw [← sectorGram_spec, ← sectorGram_spec, dagger_comp, dagger_dagger, Category.assoc]

theorem sectorFunctor_norm_le (h : IsSector μ) (f : X ⟶ Y) :
    ‖(show (multiplicity h X).space →L[ℂ] (multiplicity h Y).space from
      (sectorFunctor h).map f)‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound (postcompCLM (X := μ) f) (norm_nonneg _)
    (fun x => comp_norm_le x f)

theorem sectorFunctor_ext (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (cylinders : bordisms.CylinderSemigroup) {f g : X ⟶ Y}
    (h : ∀ i, (sectorFunctor (sector_simple.{w} sectors cylinders i)).map f =
      (sectorFunctor (sector_simple.{w} sectors cylinders i)).map g) : f = g := by
  apply sector_hom_ext sectors cylinders
  intro i x
  have ht : postcompCLM (X := sector.{w} sectors i) f = postcompCLM (X := sector.{w} sectors i) g := h i
  exact DFunLike.congr_fun ht x

end Wormholes.TracePairingData.CBU
