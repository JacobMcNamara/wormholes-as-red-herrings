module

public import Wormholes.SectorScalar
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Matrices in a decomposition into μ-sectors

Write X = ⨁ₚ μₚ, with one index for each copy of a sector.
The isometry iₚ ∶ μₚ → X and its adjoint πₚ give
∑ₚ iₚ πₚ = id_X. The (q,p) entry of f ∶ X → Y is the
scalar of πq f iₚ, zero between different sectors by (7.53).
These are ordinary complex matrices because the multiplicities
and the number of sectors here are finite.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.SectorRepresentatives

universe k

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

/-- A finite orthogonal direct sum decomposition X ≅ ⨁ₚ μₚ
with the inclusion and projection for each copy of μₚ. -/
structure SectorDecomposition (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (Y : ProjectorImage bordisms partitionFunction traceFolds) where
  Index : Type k
  [finite : Fintype Index]
  sectorIndex : Index → sectors.Index
  incl : ∀ p, sectors.rep (sectorIndex p) ⟶ Y
  retr : ∀ p, Y ⟶ sectors.rep (sectorIndex p)
  retr_eq_dagger : ∀ p, retr p = imageDagger partitionFunction traceFolds (incl p)
  incl_retr : ∀ p, incl p ≫ retr p = 𝟙 _
  incl_retr_zero : ∀ p q, p ≠ q → incl p ≫ retr q = 0
  total_id : ∑ p, retr p ≫ incl p = 𝟙 Y

attribute [instance] SectorDecomposition.finite

namespace SectorDecomposition

variable {sectors : SectorRepresentatives bordisms partitionFunction traceFolds} {X Y Y' :
  ProjectorImage bordisms partitionFunction traceFolds}
  (T : sectors.SectorDecomposition X) (cylinders : bordisms.CylinderSemigroup)
    (V : sectors.SectorDecomposition Y)

/-- The entry in row q and column p is the scalar of πq f iₚ. -/
def matrix (f : X ⟶ Y) : Matrix V.Index T.Index ℂ :=
  fun i j => sectors.scalar cylinders (T.incl j ≫ f ≫ V.retr i)

@[simp]
theorem matrix_apply (f : X ⟶ Y) (i : V.Index) (j : T.Index) :
    T.matrix cylinders V f i j = sectors.scalar cylinders (T.incl j ≫ f ≫ V.retr i) := rfl

/-- The matrix of a composite is the product of the matrices in action order. -/
theorem matrix_comp (U : sectors.SectorDecomposition Y') (f : X ⟶ Y) (g : Y ⟶ Y') :
    T.matrix cylinders U (f ≫ g) = V.matrix cylinders U g * T.matrix cylinders V f := by
  ext i j
  change sectors.scalar cylinders (T.incl j ≫ (f ≫ g) ≫ U.retr i) =
    ∑ a, sectors.scalar cylinders (V.incl a ≫ g ≫ U.retr i) * sectors.scalar cylinders (T.incl j ≫ f ≫ V.retr a)
  have hsplit : T.incl j ≫ (f ≫ g) ≫ U.retr i =
      ∑ a, (T.incl j ≫ f ≫ V.retr a) ≫ (V.incl a ≫ g ≫ U.retr i) := by
    calc
      _ = T.incl j ≫ f ≫ (∑ a, V.retr a ≫ V.incl a) ≫ g ≫ U.retr i := by
        rw [V.total_id]
        simp only [Category.id_comp, Category.assoc]
      _ = _ := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  rw [hsplit, sectors.scalar_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [sectors.scalar_comp]
  exact mul_comm _ _

/-- The identity has the identity matrix in any fixed decomposition. -/
theorem matrix_id [DecidableEq T.Index] : T.matrix cylinders T (𝟙 X) = 1 := by
  ext i j
  simp only [matrix, Category.id_comp, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    rw [T.incl_retr, sectors.scalar_id]
    simp
  · rw [T.incl_retr_zero j i (Ne.symm hij), sectors.scalar_zero]
    simp [hij]

/-- In any two such decompositions, taking the dagger gives the conjugate transpose. -/
theorem matrix_dagger (f : X ⟶ Y) :
    V.matrix cylinders T (imageDagger partitionFunction traceFolds f) =
      (T.matrix cylinders V f).conjTranspose := by
  ext i j
  change sectors.scalar cylinders (V.incl j ≫ imageDagger partitionFunction traceFolds f ≫ T.retr i) =
    star (sectors.scalar cylinders (T.incl i ≫ f ≫ V.retr j))
  have h : V.incl j ≫ imageDagger partitionFunction traceFolds f ≫ T.retr i =
      imageDagger partitionFunction traceFolds (T.incl i ≫ f ≫ V.retr j) := by
    simp only [imageDagger_comp, T.retr_eq_dagger, V.retr_eq_dagger,
      imageDagger_invol, Category.assoc]
  rw [h, sectors.scalar_dagger]

/-- A unitary categorical isomorphism gives a matrix with both unitary
identities, even when the two finite index types differ. -/
theorem matrix_unitary [DecidableEq T.Index] [DecidableEq V.Index]
    (e : X ≅ Y) (he : e.inv = imageDagger partitionFunction traceFolds e.hom) :
    (T.matrix cylinders V e.hom).conjTranspose * T.matrix cylinders V e.hom = 1 ∧
      T.matrix cylinders V e.hom * (T.matrix cylinders V e.hom).conjTranspose = 1 := by
  have hd : V.matrix cylinders T e.inv = (T.matrix cylinders V e.hom).conjTranspose := by
    rw [he, T.matrix_dagger cylinders V]
  constructor
  · have h := T.matrix_comp cylinders V T e.hom e.inv
    rw [e.hom_inv_id, T.matrix_id, hd] at h
    exact h.symm
  · have h := V.matrix_comp cylinders T V e.inv e.hom
    rw [e.inv_hom_id, V.matrix_id, hd] at h
    exact h.symm

/-- For an endomorphism in a fixed decomposition these identities give membership in
the usual finite unitary matrix group. -/
theorem matrix_mem_unitaryGroup [DecidableEq T.Index] (e : X ≅ X)
    (he : e.inv = imageDagger partitionFunction traceFolds e.hom) :
    T.matrix cylinders T e.hom ∈ Matrix.unitaryGroup T.Index ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  exact (T.matrix_unitary cylinders T e he).2

end SectorDecomposition
end Wormholes.TracePairingData.SectorRepresentatives
