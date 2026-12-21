module

public import Wormholes.BUTraceBalance
public import Wormholes.BUTraceScalar
public import Wormholes.BURepresentedDimension

/-!
# The positive trace on a simple object μ

A positive endomorphism of μ is c id_μ for c ≥ 0. Contracting it with
coev_μ and its adjoint gives c d_μ, the positive trace of (7.62).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

open scoped EndOrder

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {A : ProjectorImage bordisms partitionFunction traceFolds}

theorem positiveTrace_sector_ne_top (cylinders : bordisms.CylinderSemigroup) (ha : A.IsMinimal)
    {f : ofProjector.{w} A ⟶ ofProjector A} (hf : 0 ≤ End.of f) :
    positiveTrace cylinders f ≠ ⊤ := by
  obtain ⟨c,hc,rfl⟩ := (sector_of_minimal cylinders A ha).nonneg_scalar hf
  rw [positiveTrace_smul_id cylinders c hc, dimension_sector cylinders ha]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)

local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem barCoev_trace (a : A.HSProjector) (ha : A.IsMinimal)
    {f : ofProjector.{w} A ⟶ ofProjector A} (hf : 0 ≤ End.of f) :
    barCoev symmetricLaws unitorLaws a ≫ (f ⊠ₘ 𝟙 (barObject symmetricLaws unitorLaws (ofProjector A))) ≫
      dagger (barCoev symmetricLaws unitorLaws a) =
      ((positiveTrace cylinders f).toReal : ℂ) • 𝟙 (tensorUnit spatial partitionFunction traceFolds) := by
  obtain ⟨c,hc,rfl⟩ := (sector_of_minimal cylinders A ha).nonneg_scalar hf
  rw [tensorMap_smul_left, tensorMap_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    barCoev_pairing, smul_smul, positiveTrace_smul_id cylinders c hc, dimension_of_hsProjector cylinders a,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal (sq_nonneg _),
    Complex.ofReal_mul]

end Wormholes.TracePairingData.CBU
