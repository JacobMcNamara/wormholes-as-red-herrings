module

public import Wormholes.FiberTensor
public import Wormholes.SectorGeneratorInnerProduct

/-!
# Inner products of the rows of a tensor of two arrows

The two simple sources reduce the dagger product to a scalar. Orthogonality
of the resolution separates different occurrences of the same simple label.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData

open BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : ProjectorImage bordisms partitionFunction traceFolds}

namespace SectorRepresentatives

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
  bordisms.CylinderSemigroup) {i j : sectors.Index}

theorem gen_inner_zero_of_comp_zero (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
    (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ X) (h : g ≫ imageDagger partitionFunction traceFolds f = 0) :
    inner ℂ (sectors.basisTensor cylinders a f) (sectors.basisTensor cylinders b g) = 0 := by
  by_cases hij : i = j
  · subst j
    rw [sectors.basisTensor_gram, h, sectors.scalar_zero, ite_self]
  · exact sectors.basisTensor_orthogonal cylinders hij a b f g

theorem gen_resolution_gram (resolution : sectors.Resolution X) (f g : X ⟶ Y) (c : ℂ)
    (h : g ≫ imageDagger partitionFunction traceFolds f = c • 𝟙 X)
    (r s : Σ p : resolution.pieces, FiberIndex cylinders sectors (resolution.label p)) :
    inner ℂ (sectors.basisTensor cylinders r.2 (resolution.incl r.1 ≫ f)) (sectors.basisTensor cylinders s.2
      (resolution.incl s.1 ≫ g)) =
      if r = s then c else 0 := by
  have he (p q : resolution.pieces) :
      (resolution.incl q ≫ g) ≫ imageDagger partitionFunction traceFolds (resolution.incl p ≫ f) =
        c • (resolution.incl q ≫ resolution.retr p) := by
    rw [imageDagger_comp, ← resolution.retr_eq_dagger, Category.assoc, ← Category.assoc g,
      h, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  obtain ⟨p,a⟩ := r
  obtain ⟨q,b⟩ := s
  by_cases hpq : p = q
  · subst q
    have hc := he p p
    rw [resolution.incl_retr] at hc
    rw [sectors.basisTensor_gram, sectors.scalar_eq cylinders _ c hc]
    simp
  · have hne : (⟨p,a⟩ : Σ t : resolution.pieces, FiberIndex cylinders sectors (resolution.label t)) ≠ ⟨q,b⟩ :=
      fun e => hpq (congrArg Sigma.fst e)
    rw [ite_eq_right hne]
    apply sectors.gen_inner_zero_of_comp_zero
    rw [he, resolution.incl_retr_zero q p (Ne.symm hpq), smul_zero]

end SectorRepresentatives

namespace BoundaryOps.SymmetricLaws

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} (symmetricLaws :
    boundaryOps.SymmetricLaws)
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) {i j l m : sectors.Index}

local notation "Out" => sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
  symmetricLaws.coherent.gluing

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

theorem fusionSummandVector_gram (f f' : sectors.rep i ⟶ X) (g g' : sectors.rep j ⟶ Y) (r s : Out i j) :
    inner ℂ (symmetricLaws.fusionSummandVector sectors f g r) (symmetricLaws.fusionSummandVector sectors f'
      g' s) =
      if r = s then sectors.scalar cylinders (f' ≫ imageDagger partitionFunction traceFolds f) *
        sectors.scalar cylinders (g' ≫ imageDagger partitionFunction traceFolds g) else 0 := by
  have he : symmetricLaws.tensorMap f' g' ≫ imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap
    f g) =
      (sectors.scalar cylinders (f' ≫ imageDagger partitionFunction traceFolds f) * sectors.scalar cylinders
        (g' ≫ imageDagger partitionFunction traceFolds g)) •
        𝟙 (symmetricLaws.prod (sectors.rep i) (sectors.rep j)) := by
    unfold tensorMap
    rw [symmetricLaws.ketBoundaryIsos.partialComposition.dagger_tensorHom, ← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp]
    conv_lhs =>
      rw [sectors.scalar_same cylinders (f' ≫ imageDagger partitionFunction traceFolds f),
        sectors.scalar_same cylinders (g' ≫ imageDagger partitionFunction traceFolds g)]
    rw [symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_smul_left,
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_smul_right,
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_id, smul_smul]
  exact sectors.gen_resolution_gram cylinders (symmetricLaws.resolution sectors i j)
    (symmetricLaws.tensorMap f g)
    (symmetricLaws.tensorMap f' g') _ he r s

theorem fusionSummandVector_orthogonal (h : (i,j) ≠ (l,m))
    (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y) (f' : sectors.rep l ⟶ X) (g' : sectors.rep m ⟶ Y)
    (r : Out i j) (s : Out l m) :
    inner ℂ (symmetricLaws.fusionSummandVector sectors f g r) (symmetricLaws.fusionSummandVector sectors f'
      g' s) = 0 := by
  have he : symmetricLaws.tensorMap f' g' ≫ imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap
    f g) = 0 := by
    unfold tensorMap
    rw [symmetricLaws.ketBoundaryIsos.partialComposition.dagger_tensorHom, ← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp]
    by_cases hil : l = i
    · have hmj : m ≠ j := fun hm => h (Prod.ext hil.symm hm.symm)
      rw [sectors.separate m j hmj (g' ≫ imageDagger partitionFunction traceFolds g),
        symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_zero_right]
    · rw [sectors.separate l i hil (f' ≫ imageDagger partitionFunction traceFolds f),
        symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_zero_left]
  unfold fusionSummandVector
  apply sectors.gen_inner_zero_of_comp_zero
  erw [imageDagger_comp, Category.assoc, ← Category.assoc (symmetricLaws.tensorMap f' g'), he,
    Limits.zero_comp, Limits.comp_zero]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
