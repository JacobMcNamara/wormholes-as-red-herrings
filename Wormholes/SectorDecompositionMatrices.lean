module

public import Wormholes.AmplifiedMatrix
public import Wormholes.IntegralSectorDimensions
public import Wormholes.SectorDecompositionComposition
public import Wormholes.SectorDecompositionColumn
public import Wormholes.ResolutionTrace

/-!
# Operators in the decomposition X ≅ ⨁ₚ μₚ

Each occurrence of a representative receives its own block of coordinates.
Copying scalar entries between matching coordinates yields a faithful linear
action. When the weights are integral, its ordinary trace computes the
regular Hilbert trace.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.SectorRepresentatives

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds} {X Y Y' :
    ProjectorImage bordisms partitionFunction traceFolds}

namespace SectorDecomposition

variable (T : sectors.SectorDecomposition X) (cylinders : bordisms.CylinderSemigroup)
  (V : sectors.SectorDecomposition Y)

/-- The coordinates for each simple summand. -/
abbrev Ix := Σ p : T.Index, Fin (sectors.d cylinders (T.sectorIndex p))

/-- The action on the direct sum, with target rows and source columns. -/
def operator : (X ⟶ Y) →ₗ[ℂ] Matrix (V.Ix cylinders) (T.Ix cylinders) ℂ where
  toFun f := amplifyMatrix (fun p => sectors.d cylinders (T.sectorIndex p))
    (fun q => sectors.d cylinders (V.sectorIndex q)) (T.matrix cylinders V f)
  map_add' f g := by
    ext q p
    simp only [amplifyMatrix_apply, Matrix.add_apply, matrix_apply, Preadditive.add_comp,
      Preadditive.comp_add, sectors.scalar_add]
    split <;> simp
  map_smul' c f := by
    ext q p
    simp only [amplifyMatrix_apply, Matrix.smul_apply, RingHom.id_apply, matrix_apply,
      Linear.smul_comp, Linear.comp_smul, sectors.scalar_smul, smul_eq_mul]
    split <;> simp

theorem operator_eq_amplifyMatrix (f : X ⟶ Y) :
    T.operator cylinders V f = amplifyMatrix (fun p => sectors.d cylinders (T.sectorIndex p))
      (fun q => sectors.d cylinders (V.sectorIndex q)) (T.matrix cylinders V f) := rfl

@[simp] theorem operator_apply (f : X ⟶ Y) (q : V.Ix cylinders) (p : T.Ix cylinders) :
    T.operator cylinders V f q p =
      if q.2.val = p.2.val then T.matrix cylinders V f q.1 p.1 else 0 := rfl

theorem operator_id [DecidableEq T.Index] : T.operator cylinders T (𝟙 X) = 1 := by
  rw [operator_eq_amplifyMatrix, matrix_id, amplifyMatrix_one]

theorem operator_comp (U : sectors.SectorDecomposition Y') (f : X ⟶ Y) (g : Y ⟶ Y') :
    T.operator cylinders U (f ≫ g) = V.operator cylinders U g * T.operator cylinders V f := by
  rw [operator_eq_amplifyMatrix, T.matrix_comp cylinders V U]
  apply amplifyMatrix_mul _ (fun q => sectors.d cylinders (V.sectorIndex q))
  intro q p h
  exact sectors.scalar_ne cylinders (fun he => h (congrArg (sectors.d cylinders) he)) _

theorem operator_dagger (f : X ⟶ Y) :
    V.operator cylinders T (imageDagger partitionFunction traceFolds f) =
      (T.operator cylinders V f).conjTranspose := by
  rw [operator_eq_amplifyMatrix, operator_eq_amplifyMatrix, T.matrix_dagger cylinders V,
    amplifyMatrix_conjTranspose]

/-- The zeroth coordinate in each nonempty block recovers the scalar entry. -/
theorem operator_injective : Function.Injective (T.operator cylinders V) := by
  intro f g h
  apply T.comp_ext cylinders
  intro p
  apply V.hom_ext_scalar cylinders
  intro q _
  have he := congrArg (fun M : Matrix (V.Ix cylinders) (T.Ix cylinders) ℂ =>
    M ⟨q, ⟨0, sectors.d_pos cylinders _⟩⟩ ⟨p, ⟨0, sectors.d_pos cylinders _⟩⟩) h
  simpa only [operator_apply, ite_true, matrix_apply, Category.assoc] using he

end SectorDecomposition

namespace Resolution

/-- Integral weights make the regular Hilbert trace an ordinary matrix trace. -/
theorem trace_operator (resolution : sectors.Resolution Y) (cylinders : bordisms.CylinderSemigroup)
    (h : sectors.IntegralSectorDimensions cylinders)
    (f : Y ⟶ Y) (a : bordisms.HSHom partitionFunction Y.obj Y.obj) (ha : regularL partitionFunction traceFolds
      a = Y.projector) :
    inner ℂ a (f.val Y.obj a) = (resolution.decomposition.operator cylinders resolution.decomposition
      f).trace := by
  rw [resolution.trace_matrix cylinders f a ha, SectorDecomposition.operator_eq_amplifyMatrix,
    amplifyMatrix_trace]
  simp only [← sectors.d_eq_sectorDimension cylinders h, Complex.ofReal_natCast]
  rfl

end Resolution
end Wormholes.TracePairingData.SectorRepresentatives
