module

public import Wormholes.KernelColumnSpan
public import Wormholes.ReferencePair

/-!
# Reference arrows acting on state spaces

An arrow changes the reference by precomposition with its adjoint. Its
action is linear in the state and conjugate linear in the arrow.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix

namespace Wormholes.TracePairingData.MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {B : κ → Type*} [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector}
  (diagrams : MorphismDiagrams Y B y) (cylinders : bordisms.CylinderSemigroup)
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ a, sectors.Resolution (Y a)) {J O N : ProjectorImage bordisms partitionFunction traceFolds}

attribute [local irreducible] eval

/-- Change the reference of a state by a supported arrow. -/
def refOp (f : J ⟶ O) : diagrams.kernelSpan cylinders hi T J →ₗ[ℂ] diagrams.kernelSpan cylinders hi T O :=
  (diagrams.referencePair cylinders hi f).op T

@[simp] theorem refOp_vec (f : J ⟶ O) (p : diagrams.KernelIndex J) :
    diagrams.refOp cylinders hi T f (diagrams.vec cylinders hi T p) =
      diagrams.vec cylinders hi T ((diagrams.referencePair cylinders hi f).forward p) :=
  (diagrams.referencePair cylinders hi f).op_vec T p

theorem refOp_vec_apply (f : J ⟶ O) (p : diagrams.KernelIndex J) (q : diagrams.KernelIndex O) :
    (diagrams.refOp cylinders hi T f (diagrams.vec cylinders hi T p)).val q =
      star p.vector ⬝ᵥ (diagrams.eval cylinders hi T p.label q.label
        (imageDagger partitionFunction traceFolds q.morphism ≫ imageDagger partitionFunction traceFolds f ≫
          p.morphism)).mulVec q.vector := by
  rw [diagrams.refOp_vec, diagrams.vec_apply]
  rfl

@[simp] theorem refOp_id (J : ProjectorImage bordisms partitionFunction traceFolds) :
    diagrams.refOp cylinders hi T (𝟙 J) = LinearMap.id := by
  apply vec_ext
  intro p
  rw [diagrams.refOp_vec, diagrams.referencePair_id_forward, LinearMap.id_apply]

theorem refOp_comp (f : J ⟶ O) (g : O ⟶ N) :
    diagrams.refOp cylinders hi T (f ≫ g) = (diagrams.refOp cylinders hi T g).comp (diagrams.refOp cylinders
      hi T f) := by
  apply vec_ext
  intro p
  rw [LinearMap.comp_apply, diagrams.refOp_vec, diagrams.referencePair_comp_forward,
    diagrams.refOp_vec, diagrams.refOp_vec]

theorem refOp_add (f g : J ⟶ O) :
    diagrams.refOp cylinders hi T (f + g) = diagrams.refOp cylinders hi T f + diagrams.refOp cylinders hi T
      g := by
  apply vec_ext
  intro p
  apply state_ext
  intro q
  rw [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply]
  simp only [diagrams.refOp_vec_apply, imageDagger_add, Preadditive.add_comp,
    Preadditive.comp_add, map_add, Matrix.add_mulVec, dotProduct_add]

theorem refOp_smul (c : ℂ) (f : J ⟶ O) :
    diagrams.refOp cylinders hi T (c • f) = star c • diagrams.refOp cylinders hi T f := by
  apply vec_ext
  intro p
  apply state_ext
  intro q
  rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply]
  simp only [diagrams.refOp_vec_apply, imageDagger_smul, Linear.smul_comp,
    Linear.comp_smul, map_smul, Matrix.smul_mulVec, dotProduct_smul]

/-- The conjugate-linear dependence on the reference arrow, bundled. -/
def refOpConj (J O : ProjectorImage bordisms partitionFunction traceFolds) :
    (J ⟶ O) →ₗ⋆[ℂ] (diagrams.kernelSpan cylinders hi T J →ₗ[ℂ] diagrams.kernelSpan cylinders hi T O) where
  toFun := diagrams.refOp cylinders hi T
  map_add' := diagrams.refOp_add cylinders hi T
  map_smul' := diagrams.refOp_smul cylinders hi T

@[simp] theorem refOpConj_apply (f : J ⟶ O) :
    diagrams.refOpConj cylinders hi T J O f = diagrams.refOp cylinders hi T f := rfl

@[simp] theorem refOp_zero (J O : ProjectorImage bordisms partitionFunction traceFolds) :
    diagrams.refOp cylinders hi T (0 : J ⟶ O) = 0 :=
  map_zero (diagrams.refOpConj cylinders hi T J O)

theorem refOp_sum {ι : Type*} (s : Finset ι) (f : ι → (J ⟶ O)) :
    diagrams.refOp cylinders hi T (∑ i ∈ s, f i) = ∑ i ∈ s, diagrams.refOp cylinders hi T (f i) :=
  map_sum (diagrams.refOpConj cylinders hi T J O) f s

end Wormholes.TracePairingData.MorphismDiagrams
