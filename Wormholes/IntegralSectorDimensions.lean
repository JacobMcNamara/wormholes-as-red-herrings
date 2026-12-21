module

public import Wormholes.FusionDimension
public import Wormholes.AlternatingNorm

/-!
# The dimensions d_μ in (9.9) and the two sides of (9.11)

The trace gives a real number d_μ ≥ 1 for each μ. The permutation
argument in §9.3.1 proves integrality without assuming a QFT.
To form finite index types uniformly Lean uses the natural number
⌊d_μ⌋, then `d_eq_sectorDimension` identifies its real value with d_μ.

For each μ,ν independently, the dimensions in (9.11) agree.
Choosing a unitary between the two sides is the first step. It
remains to make the choices coherent for all μ,ν.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {traceFolds : bordisms.TraceFolds} {partitionFunction : PartitionFunction reflection}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)

/-- The source-only input to antisymmetrization. A fixed strand
multiplies the trace by the dimension. Joining an existing strand
leaves it unchanged. -/
structure PermutationKets (bordisms : TracePairingData reflection) (partitionFunction :
    PartitionFunction reflection) (d : ℝ) where
  obj : ℕ → Obj
  ket : ∀ n : ℕ, Equiv.Perm (Fin n) → bordisms.HSHom partitionFunction (obj n) (obj n)
  trace : ∀ n : ℕ, Equiv.Perm (Fin n) → ℝ
  empty : trace 0 1 = 1
  insert : ∀ (n : ℕ) (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)),
    trace (n+1) (Equiv.Perm.decomposeFin.symm (p, σ)) =
      (if p = 0 then d else 1) * trace n σ
  gram : ∀ n σ τ, (inner ℂ (ket n σ) (ket n τ)).re = trace n (σ⁻¹ * τ)

theorem PermutationKets.integral {d : ℝ} (V : bordisms.PermutationKets partitionFunction d) : ∃ m : ℕ, d =
    (m : ℝ) :=
  exists_nat_eq_of_permutation_gram d V.trace V.empty V.insert V.ket V.gram

namespace SectorRepresentatives

/-- The assertion d_μ ∈ ℕ for every μ, proved using (9.7)–(9.8). -/
def IntegralSectorDimensions : Prop := ∀ i, ∃ m : ℕ, sectors.sectorDimension cylinders i = (m : ℝ)

theorem integralSectorDimensions_of_permutationKets
    (V : ∀ i, bordisms.PermutationKets partitionFunction (sectors.sectorDimension cylinders i)) :
      sectors.IntegralSectorDimensions cylinders :=
  fun i => (V i).integral

/-- Natural number used to index the standard basis of ℂ^{d_μ}.
See `d_eq_sectorDimension` for its equality to the trace. -/
def d (μ : sectors.Index) : ℕ := ⌊sectors.sectorDimension cylinders μ⌋₊

theorem d_eq_sectorDimension (h : sectors.IntegralSectorDimensions cylinders) (i : sectors.Index) :
    (sectors.d cylinders i : ℝ) = sectors.sectorDimension cylinders i := by
  obtain ⟨n, hn⟩ := h i
  rw [d, hn, Nat.floor_natCast]

theorem d_pos (i : sectors.Index) : 0 < sectors.d cylinders i :=
  Nat.floor_pos.mpr (sectors.sectorDimension_ge_one cylinders i)

theorem d_unit (spatial : bordisms.SpatialData) : sectors.d cylinders (sectors.unitIndex spatial) = 1 := by
  rw [d, sectors.sectorDimension_unit, Nat.floor_one]

variable {disjointUnion : bordisms.TensorData} (partialComposition : disjointUnion.PartialComposition)
  (hL : partialComposition.Gluing)

theorem d_fusion (h : sectors.IntegralSectorDimensions cylinders) (i j : sectors.Index)
    (resolution : sectors.Resolution (sectors.fusionObject cylinders partialComposition hL i j)) :
    sectors.d cylinders i * sectors.d cylinders j = ∑ p : resolution.pieces, sectors.d cylinders
      (resolution.label p) := by
  apply Nat.cast_injective (R := ℝ)
  simp only [Nat.cast_mul, Nat.cast_sum, sectors.d_eq_sectorDimension cylinders h]
  exact sectors.fusion_dimension cylinders partialComposition hL i j resolution

abbrev InputIndex (i j : sectors.Index) := Fin (sectors.d cylinders i) × Fin (sectors.d cylinders j)

abbrev OutputIndex (i j : sectors.Index) :=
  Σ p : (sectors.fusion cylinders partialComposition hL i j).pieces, Fin (sectors.d cylinders
    ((sectors.fusion cylinders partialComposition hL i j).label p))

theorem fusion_card (h : sectors.IntegralSectorDimensions cylinders) (i j : sectors.Index) :
    Fintype.card (sectors.InputIndex cylinders i j) = Fintype.card (sectors.OutputIndex cylinders
      partialComposition hL i j) := by
  simp only [InputIndex, OutputIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  exact sectors.d_fusion cylinders partialComposition hL h i j _

/-- Pairwise unitaries in coordinates. The indexing records multiplicity
by using every occurrence in the chosen orthogonal resolution. -/
def pairwiseUnitary (h : sectors.IntegralSectorDimensions cylinders) (i j : sectors.Index) :
    EuclideanSpace ℂ (sectors.InputIndex cylinders i j) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (sectors.OutputIndex cylinders
      partialComposition hL i j) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Fintype.equivOfCardEq (sectors.fusion_card cylinders
    partialComposition hL h i j))

end SectorRepresentatives

namespace Realization
variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {identities : AnalyticData kets}
    (𝒵 : Realization identities partitionFunction)

include 𝒵 in
theorem integralSectorDimensions (sectors : SectorRepresentatives bordisms partitionFunction
    identities.traceFolds) : sectors.IntegralSectorDimensions cylinders :=
  fun i => ⟨_, 𝒵.sectorDimension_eq_finrank sectors i⟩

theorem sectorFiber_finrank (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)
    (i : sectors.Index) :
    sectors.d cylinders i = Module.finrank ℂ (𝒵.sectorFiber sectors i) := by
  rw [SectorRepresentatives.d, 𝒵.sectorDimension_eq_finrank sectors i, Nat.floor_natCast]

end Realization
end Wormholes.TracePairingData
