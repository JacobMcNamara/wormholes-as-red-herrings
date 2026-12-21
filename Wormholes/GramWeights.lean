module
public import Wormholes.SectorDecompositionTrace
public import Wormholes.SectorCoevaluation
public import Wormholes.PowerProjection

/-!
# Witness Gram values and finite coordinate dimensions

The identity trace identifies the cardinality of a resolution's coordinates
with the squared Hilbert norm of its witness. Tensor products and duals then
give the dimensions of powers and of the power–dual products used for cups.
-/
@[expose] public noncomputable section
open CategoryTheory
open scoped Classical
namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

namespace SectorRepresentatives
variable {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
  {X : ProjectorImage bordisms partitionFunction traceFolds}

/-- The number of resolved coordinates is the Gram value of a source witness. -/
theorem Resolution.card_eq_inner (resolution : sectors.Resolution X) (cylinders : bordisms.CylinderSemigroup)
    (hi : sectors.IntegralSectorDimensions cylinders) (x : X.HSProjector) :
    (Fintype.card (resolution.decomposition.Ix cylinders) : ℂ) = inner ℂ x.ket x.ket := by
  have h := resolution.trace_operator cylinders hi (𝟙 X) x.ket x.eq
  rw [resolution.decomposition.operator_id] at h
  change inner ℂ x.ket (X.projector X.obj x.ket) = _ at h
  rw [x.fix cylinders, Matrix.trace_one] at h
  exact h.symm

/-- A representative witness has Gram value equal to its integral size. -/
theorem repHSProjector_inner (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (cylinders : bordisms.CylinderSemigroup)
    (hi : sectors.IntegralSectorDimensions cylinders) (i : sectors.Index) :
    inner ℂ ((sectors.rep i).hsProjector cylinders (sectors.minimal i)).ket ((sectors.rep i).hsProjector
      cylinders (sectors.minimal i)).ket =
      (sectors.d cylinders i : ℂ) := by
  let x := (sectors.rep i).hsProjector cylinders (sectors.minimal i)
  have hdim : ‖x.ket‖^2 = (sectors.d cylinders i : ℝ) := by
    calc
      _ = sectors.sectorDimension cylinders i := ((sectors.rep i).dimension_eq cylinders (sectors.minimal
        i) x.ket x.eq).symm
      _ = _ := (sectors.d_eq_sectorDimension cylinders hi i).symm
  change inner ℂ x.ket x.ket = (sectors.d cylinders i : ℂ)
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, hdim,
    Complex.ofReal_natCast]

end SectorRepresentatives

namespace BoundaryOps.SymmetricLaws
variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} (symmetricLaws :
    boundaryOps.SymmetricLaws)
  {X Y : ProjectorImage bordisms partitionFunction traceFolds}

/-- Gram values multiply under products of represented projections. -/
theorem prodHSProjector_inner (x : X.HSProjector) (y : Y.HSProjector) :
    inner ℂ (symmetricLaws.prodHSProjector x y).ket (symmetricLaws.prodHSProjector x y).ket =
      inner ℂ x.ket x.ket * inner ℂ y.ket y.ket :=
  disjointUnion.tensor_inner partitionFunction x.ket x.ket y.ket y.ket

/-- Passing to the dual projection preserves the witness Gram value. -/
theorem dualHSProjector_inner (x : X.HSProjector) :
    inner ℂ (symmetricLaws.dualHSProjector x).ket (symmetricLaws.dualHSProjector x).ket =
      inner ℂ x.ket x.ket := by
  simp only [inner_self_eq_norm_sq_to_K, symmetricLaws.dual_norm]

/-- A degree-`n` power witness has dimension equal to the `n`th power of its size. -/
theorem powerHSProjector_inner (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (i : sectors.Index) (n : ℕ) :
    inner ℂ (symmetricLaws.powerHSProjector sectors i n).ket (symmetricLaws.powerHSProjector sectors i n).ket =
      (sectors.d cylinders i : ℂ)^n := by
  induction n with
  | zero =>
    change inner ℂ (spatial.emptyKet partitionFunction) (spatial.emptyKet partitionFunction) =
      (sectors.d cylinders i : ℂ)^0
    rw [inner_self_eq_norm_sq_to_K, spatial.emptyKet_norm]
    norm_num
  | succ n ih =>
    change inner ℂ
      (disjointUnion.tensor partitionFunction _ _ _ _ ((sectors.rep i).hsProjector cylinders
        (sectors.minimal i)).ket (symmetricLaws.powerHSProjector sectors i n).ket)
      (disjointUnion.tensor partitionFunction _ _ _ _ ((sectors.rep i).hsProjector cylinders
        (sectors.minimal i)).ket (symmetricLaws.powerHSProjector sectors i n).ket) = _
    rw [disjointUnion.tensor_inner, sectors.repHSProjector_inner cylinders
      (symmetricLaws.integralSectorDimensions sectors) i, ih, pow_succ']

/-- The mixed power–dual witness has the cardinality of the corresponding
pair of finite word-coordinate sets. -/
theorem power_dual_inner_card (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (i : sectors.Index) (n : ℕ) :
    let x := symmetricLaws.prodHSProjector (symmetricLaws.powerHSProjector sectors i (n+1))
      (symmetricLaws.dualHSProjector (symmetricLaws.powerHSProjector sectors i n))
    inner ℂ x.ket x.ket =
      (Fintype.card ((Fin (n+1) → Fin (sectors.d cylinders i)) × (Fin n → Fin (sectors.d cylinders i))) :
        ℂ) := by
  dsimp only
  rw [symmetricLaws.prodHSProjector_inner, symmetricLaws.dualHSProjector_inner,
    symmetricLaws.powerHSProjector_inner, symmetricLaws.powerHSProjector_inner]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
