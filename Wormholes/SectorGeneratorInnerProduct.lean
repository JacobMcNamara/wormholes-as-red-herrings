module

public import Wormholes.ExtendedHilbertSpace

/-!
# Inner products of normalized sector generators

On one simple source the Schur coefficient of the dagger product is the
unscaled inner product divided by the squared norm of its projection ket.
Different copies are orthogonal in the Hilbert direct sum.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.SectorRepresentatives

open BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (cylinders : bordisms.CylinderSemigroup)
  {i j : sectors.Index} {X : ProjectorImage bordisms partitionFunction traceFolds}

theorem ket_norm_ne_zero (i : sectors.Index) : ‖(repHSProjector cylinders sectors i).ket‖ ≠ 0 :=
  (zero_lt_one.trans_le (projector_norm_one_le partitionFunction traceFolds (sectors.minimal i).1
    (sectors.minimal i).2.1
    (repHSProjector cylinders sectors i).eq)).ne'

theorem sectorKet_gram (f g : sectors.rep i ⟶ X) :
    inner ℂ (sectors.sectorKet cylinders f) (sectors.sectorKet cylinders g) =
      sectors.scalar cylinders (g ≫ imageDagger partitionFunction traceFolds f) * (‖(repHSProjector cylinders
        sectors i).ket‖ : ℂ) ^ 2 := by
  let x := repHSProjector cylinders sectors i
  have h := x.outKet_inner_postcomp f (𝟙 _) g
  rw [Category.id_comp, sectors.scalar_same cylinders (g ≫ imageDagger partitionFunction traceFolds f),
    x.outKet_smul,
    x.outKet_id cylinders, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  exact h

theorem basisTensor_gram (a b : FiberIndex cylinders sectors i) (f g : sectors.rep i ⟶ X) :
    inner ℂ (sectors.basisTensor cylinders a f) (sectors.basisTensor cylinders b g) =
      if a = b then sectors.scalar cylinders (g ≫ imageDagger partitionFunction traceFolds f) else 0 := by
  by_cases hab : a = b
  · subst b
    have hn := Complex.ofReal_ne_zero.mpr (sectors.ket_norm_ne_zero cylinders i)
    rw [ite_eq_left rfl, basisTensor, basisTensor, lp.inner_single_left, lp.single_apply_self,
      inner_smul_left, inner_smul_right, sectors.sectorKet_gram, map_inv₀, Complex.conj_ofReal]
    field_simp
  · have h : (⟨i,a⟩ : sectors.SectorFiberIndex cylinders) ≠ ⟨i,b⟩ := by simpa using hab
    rw [ite_eq_right hab, basisTensor, basisTensor, lp.inner_single_left, lp.single_apply_ne _ _ _ h,
      inner_zero_right]

theorem basisTensor_orthogonal (h : i ≠ j) (a : FiberIndex cylinders sectors i)
    (b : FiberIndex cylinders sectors j)
    (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ X) :
    inner ℂ (sectors.basisTensor cylinders a f) (sectors.basisTensor cylinders b g) = 0 := by
  have hne : (⟨i,a⟩ : sectors.SectorFiberIndex cylinders) ≠ ⟨j,b⟩ := fun he => h (congrArg Sigma.fst he)
  rw [basisTensor, basisTensor, lp.inner_single_left, lp.single_apply_ne _ _ _ hne, inner_zero_right]

end Wormholes.TracePairingData.SectorRepresentatives
