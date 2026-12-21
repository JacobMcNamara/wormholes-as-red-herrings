module

public import Wormholes.BUBordismDegree
public import Wormholes.BUOneCylinder
public import Wormholes.BUPresentation
public import Wormholes.BUFactorization

/-!
# The obstruction to ER = EPR from the bordism grading

For each β > 0, B is a zero object in 𝒞_BU if and only if
ζ(tr_Bord C_B(β)) = 0. Use the norm of |C_B(β/2)⟩ and the fact
that composition with this cylinder detects endomorphisms of B.

If there is only the μ = ∅ sector, every B with nonzero bordism
class [B] is a zero object in 𝒞_BU. See (7.60) and the discussion
that follows it.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X : CBU.{w} bordisms partitionFunction traceFolds} {a : boundaryOps.BordismGroup}

theorem isZero_embedding_iff_thermal (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds)
    (cylinders : bordisms.CylinderSemigroup) (A : Obj) (s : ℝ) (hs : 0 < s) :
    Limits.IsZero (embedding.{w}.obj (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)) ↔
      partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s)) = 0 := by
  have h := bordisms.overlap partitionFunction (cylinders.cyl A (s / 2)) (cylinders.cyl A (s / 2))
  have hp := half_pos hs
  rw [tracePairing, cylinders.self A _ hp, ← cylinders.add A _ _ hp hp, add_halves] at h
  rw [Limits.IsZero.iff_id_eq_zero, ← h, inner_self_eq_zero]
  let d : CBUvN bordisms partitionFunction traceFolds := ⟨A⟩
  let E := embedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds)
  have e : 𝟙 (E.obj d) = 0 ↔ 𝟙 d = 0 := by
    rw [← E.map_id, ← E.map_zero]
    exact E.map_injective.eq_iff
  rw [e]
  constructor
  · intro he
    exact congrArg (fun f : d ⟶ d => f.val A (bordisms.ket partitionFunction (cylinders.cyl A (s / 2)))) he
  · intro hz
    exact Subtype.ext (inBicommutant_ext_one_cyl partitionFunction traceFolds cylinders (inBicommutant_id
      partitionFunction traceFolds A)
      (inBicommutant_zero partitionFunction traceFolds) _ hp hz)

theorem HasBordismDegree.isZero_of_single_sector (hx : X.HasBordismDegree boundaryOps a) (ha : a ≠ 0)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
      (hone : Subsingleton sectors.Index) : Limits.IsZero X := by
  obtain ⟨i,⟨e,_⟩,_⟩ := sector_classification sectors cylinders (hartle_hawking_simple.{w} cylinders spatial
    partitionFunction traceFolds)
  have hi : (sector.{w} sectors i).HasBordismDegree boundaryOps 0 :=
    (embedding_degree boundaryOps partitionFunction traceFolds spatial.empty).of_retract e.hom e.inv e.hom_inv_id
  rw [Limits.IsZero.iff_id_eq_zero]
  apply sector_hom_ext sectors cylinders
  intro j f
  rw [Category.comp_id, Limits.comp_zero]
  obtain rfl : j = i := hone.elim j i
  exact hi.orthogonal hx (Ne.symm ha) f

theorem ER_eq_EPR.thermal_zero (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
    (traceFolds : bordisms.TraceFolds) (h : ER_eq_EPR symmetricLaws.glue symmetricLaws.ketBoundaryIsos
      partitionFunction)
    {A : Obj} (ha : boundaryOps.bordismClass A ≠ 0) (s : ℝ) (hs : 0 < s) :
    partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s)) = 0 := by
  let W := sectorRepresentatives partitionFunction traceFolds cylinders
  have hone := (factorization_iff_single_sector symmetricLaws.glue symmetricLaws.ketBoundaryIsos unitorLaws
    symmetricLaws.posts W).mp h
  exact (isZero_embedding_iff_thermal.{0} partitionFunction traceFolds cylinders A s hs).mp
    ((embedding_degree boundaryOps partitionFunction traceFolds A).isZero_of_single_sector ha W hone)

end Wormholes.TracePairingData.CBU
