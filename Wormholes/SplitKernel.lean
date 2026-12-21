module

public import Wormholes.KernelSlice
public import Wormholes.TensorEvaluation
public import Wormholes.MorphismKernel

/-!
# Matrix coefficients of a tensor product

Use Frobenius reciprocity on the first output of each of the two
morphisms. Sum over the first matrix indices to express the original
kernel in terms of the kernels of the resulting morphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker Classical

namespace MorphismDiagrams
variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  (diagrams₁ : MorphismDiagrams X E x) (symmetricLaws : boundaryOps.SymmetricLaws) (diagrams₂ :
    MorphismDiagrams Y B y)
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds} (T : ∀ p : ι × κ,
    sectors.Resolution (symmetricLaws.prod (X p.1) (Y p.2)))
  (T' : ∀ a, sectors.Resolution (Y a))
  {O : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector) {i j : ι}


def entryArrow (i j : ι) (u : E i) (v : E j) : X j ⟶ X i :=
  (diagrams₁.exists_entry_slice symmetricLaws diagrams₂ i j u v).choose.2

def splitLeft (r : X j ⟶ X i) (a : κ) (f : O ⟶ symmetricLaws.prod (X i) (Y a))
    (p : E i × B a → ℂ) (u : E i) : diagrams₂.KernelIndex (symmetricLaws.prod O (symmetricLaws.dualObj (x j))) :=
  ⟨a,symmetricLaws.dualizeFirstOutput (y a) (x j) o (f ≫ symmetricLaws.tensorMap (imageDagger partitionFunction
    traceFolds r) (𝟙 _)),
    fun t => p (u,t)⟩

def splitRight (b : κ) (g : O ⟶ symmetricLaws.prod (X j) (Y b)) (q : E j × B b → ℂ) (v : E j) :
    diagrams₂.KernelIndex (symmetricLaws.prod O (symmetricLaws.dualObj (x j))) :=
  ⟨b,symmetricLaws.dualizeFirstOutput (y b) (x j) o g,fun t => q (v,t)⟩

private theorem split_sum {I J A D : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype D]
    (M : Matrix (I × A) (J × D) ℂ) (p : I × A → ℂ) (q : J × D → ℂ) :
    star p ⬝ᵥ M.mulVec q =
      ∑ i, ∑ j, star (fun a => p (i,a)) ⬝ᵥ
        (M.submatrix (fun a => (i,a)) (fun b => (j,b))).mulVec (fun b => q (j,b)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.star_apply,
    Finset.mul_sum, Matrix.submatrix_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

attribute [local irreducible] tensor eval matrixSpace

theorem split_kernel (a b : κ)
    (f : O ⟶ symmetricLaws.prod (X i) (Y a)) (g : O ⟶ symmetricLaws.prod (X j) (Y b))
    (p : E i × B a → ℂ) (q : E j × B b → ℂ) :
    (diagrams₁.tensor symmetricLaws diagrams₂).kernelOfHom cylinders (symmetricLaws.integralSectorDimensions
      sectors) T ⟨(i,a),f,p⟩ ⟨(j,b),g,q⟩ =
      ∑ u : E i, ∑ v : E j, diagrams₂.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T'
        (splitLeft (x := x) symmetricLaws diagrams₂ o (diagrams₁.entryArrow symmetricLaws diagrams₂ i j u
          v) a f p u)
        (splitRight (x := x) symmetricLaws diagrams₂ o b g q v) := by
  change star p ⬝ᵥ ((diagrams₁.tensor symmetricLaws diagrams₂).eval cylinders
    (symmetricLaws.integralSectorDimensions sectors) T (i,a) (j,b)
    (imageDagger partitionFunction traceFolds g ≫ f)).mulVec q = _
  rw [split_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  let z := diagrams₁.exists_entry_slice symmetricLaws diagrams₂ i j u v
  rw [← z.choose_spec.2 a b _
        ((diagrams₁.tensor symmetricLaws diagrams₂).eval_mem cylinders (symmetricLaws.integralSectorDimensions
          sectors) T (i,a) (j,b) _),
    diagrams₁.matrixSlice_eval symmetricLaws diagrams₂ (symmetricLaws.integralSectorDimensions sectors) T
      T' z.choose z.choose_spec.1,
    symmetricLaws.partialTraceAgainst_product _ _ _ o]
  rfl


end MorphismDiagrams
end Wormholes.TracePairingData
