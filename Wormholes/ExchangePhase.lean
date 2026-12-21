module

public import Wormholes.InsertionBasisPhase
public import Wormholes.BiSwapSquare

/-!
# How exchange scalars change under label-dependent signs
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
  {symmetricLaws : boundaryOps.SymmetricLaws} {sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds}
  {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}


  {J O : ProjectorImage bordisms partitionFunction traceFolds}
  {I : ProjectorImage bordisms partitionFunction traceFolds}
  (A : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector)
  (A' : TensorInsertion symmetricLaws sectors I diagrams) (i : I.HSProjector)

namespace TensorInsertion
variable {e e' : ℂ} (s s' : κ → ℂ) (hs : diagrams.Preserves s) (hs' : diagrams.Preserves s')
  (ha : ∀ a, s (A.withFactor a) = s a) (hb : ∀ a, s' (A'.withFactor a) = s' a)

attribute [local irreducible] kernelOfHom

theorem exchanges_reverse (hi : ∀ a b, boundaryOps.comp (boundaryOps.swap b a) (boundaryOps.swap a b) =
    boundaryOps.ident (disjointUnion.obj a b))
    (he : e ^ 2 = 1) (h : A.Exchanges k A' i e) : A'.Exchanges i A k e := by
  intro T J j p q
  let referencePair := diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
    (symmetricLaws.headSwap i k j).hom
  have ht := h T j p (referencePair.backward q)
  unfold referencePair at ht
  rw [← (diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
    (symmetricLaws.headSwap i k j).hom).adjoint,
    ← diagrams.referencePair_comp_forward, symmetricLaws.headSwap_invol _ _ _ hi,
    diagrams.referencePair_id_forward] at ht
  rw [ht, ← mul_assoc, ← pow_two, he, one_mul]
  exact referencePair.adjoint T _ _

theorem phase_insertFactor (j : J.HSProjector) (p : diagrams.KernelIndex J) :
    (A.phase s hs ha).insertFactor k j p = (A.insertFactor k j p).scale (s p.label) := rfl

theorem reference_scale (r : J ⟶ O) (p : diagrams.KernelIndex J) (c : ℂ) :
    (diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).forward (p.scale c) =
      ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).forward p).scale
        c := by
  change (⟨p.label,imageDagger partitionFunction traceFolds r ≫ (c • p.morphism),p.vector⟩ :
    diagrams.KernelIndex O) =
    ⟨p.label,c • (imageDagger partitionFunction traceFolds r ≫ p.morphism),p.vector⟩
  rw [Linear.comp_smul]

theorem exchanges_phase (h : A.Exchanges k A' i e)
    (he : ∀ a, s (A'.withFactor a) * s' a * e = e' * (s' (A.withFactor a) * s a)) :
    (A.phase s hs ha).Exchanges k (A'.phase s' hs' hb) i e' := by
  intro T J j p q
  rw [phase_insertFactor, phase_insertFactor, phase_insertFactor, phase_insertFactor, A.put_scale, A'.put_scale,
    reference_scale (symmetricLaws := symmetricLaws), reference_scale (symmetricLaws := symmetricLaws)]
  simp only [diagrams.kernelOfHom_scale_left, h T j p q]
  change s (A'.withFactor p.label) * (s' p.label * (e * _)) =
    e' * (s' (A.withFactor p.label) * (s p.label * _))
  simp only [← mul_assoc, he p.label]

theorem exchanges_phase_right (h : A.Exchanges k A' i (1 : ℂ))
    (he : e ^ 2 = 1) (hsc : ∀ a, s' (A.withFactor a) = e * s' a) :
    A.Exchanges k (A'.phase s' hs' hb) i e := by
  intro T J j p q
  rw [phase_insertFactor, phase_insertFactor, A.put_scale, reference_scale (symmetricLaws := symmetricLaws)]
  simp only [diagrams.kernelOfHom_scale_left, h T j p q, one_mul]
  change s' p.label * _ = e * (s' (A.withFactor p.label) * _)
  rw [hsc, ← mul_assoc, ← mul_assoc, ← pow_two, he, one_mul]

end TensorInsertion


end MorphismDiagrams
end Wormholes.TracePairingData
