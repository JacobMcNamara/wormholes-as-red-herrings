module

public import Wormholes.TwoActions
public import Wormholes.GramMatch

/-!
# Comparing two traced actions and the arrows between them

All compatibility tests on the source side can be carried out directly
on supported arrows, without reference to their coordinate matrices.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical
namespace Wormholes

universe u

def twoIx (I J : Type u) : Bool → Type u
  | false => I
  | true => J

instance {I J : Type u} [Fintype I] [Fintype J] : ∀ i, Fintype (twoIx I J i)
  | false => inferInstanceAs (Fintype I)
  | true => inferInstanceAs (Fintype J)

namespace TracePairingData.ProjectorImage.TracedAction

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  {I J : Type u} {B C K : Type*} [Group B] [Group C] [Fintype I] [Fintype J]
  {M : MatrixAction B I} {N : MatrixAction C J}
  (a : X.TracedAction M) (b : Y.TracedAction N)
  (cylinders : bordisms.CylinderSemigroup) (resolution₁ : sectors.Resolution X) (resolution₂ :
    sectors.Resolution Y)
  (U : K → Matrix I J ℂ) (p : K → (Y ⟶ X))

def bridge (k : K) := resolution₂.decomposition.operator cylinders resolution₁.decomposition (p k)

theorem twoActions (hi : sectors.IntegralSectorDimensions cylinders)
    (hl : ∀ g k, ∃ k', M.mat g * U k = U k' ∧ p k ≫ a.act g = p k')
    (hr : ∀ k h, ∃ k', U k * N.mat h = U k' ∧ b.act h ≫ p k = p k')
    (hc : ∀ k l, ∃ c : ℂ, ∃ g,
      U k * (U l)ᴴ = c • M.mat g ∧ imageDagger partitionFunction traceFolds (p l) ≫ p k = c • a.act g) :
    TwoActions (E := twoIx I J) (C := twoIx (resolution₁.decomposition.Ix cylinders)
      (resolution₂.decomposition.Ix cylinders))
      M.mat (a.matrix cylinders resolution₁) N.mat (b.matrix cylinders resolution₂) U (bridge cylinders
        resolution₁ resolution₂ p) where
  base := a.character cylinders resolution₁ hi
  top := b.character cylinders resolution₂ hi
  left g k := by
    obtain ⟨k',hm,hp⟩ := hl g k
    refine ⟨k',hm,?_⟩
    exact (resolution₂.decomposition.operator_comp cylinders resolution₁.decomposition
      resolution₁.decomposition (p k) (a.act g)).symm.trans
      (congrArg (resolution₂.decomposition.operator cylinders resolution₁.decomposition) hp)
  right k h := by
    obtain ⟨k',hm,hp⟩ := hr k h
    refine ⟨k',hm,?_⟩
    exact (resolution₂.decomposition.operator_comp cylinders resolution₂.decomposition
      resolution₁.decomposition (b.act h) (p k)).symm.trans
      (congrArg (resolution₂.decomposition.operator cylinders resolution₁.decomposition) hp)
  reduce k l := by
    obtain ⟨c,g,hm,hp⟩ := hc k l
    refine ⟨c,g,hm,?_⟩
    change resolution₂.decomposition.operator cylinders resolution₁.decomposition (p k) *
      (resolution₂.decomposition.operator cylinders resolution₁.decomposition (p l))ᴴ =
      c • resolution₁.decomposition.operator cylinders resolution₁.decomposition (a.act g)
    rw [← resolution₂.decomposition.operator_dagger cylinders
      resolution₁.decomposition, ← resolution₁.decomposition.operator_comp cylinders resolution₂.decomposition
      resolution₁.decomposition,
      hp, map_smul]

end TracePairingData.ProjectorImage.TracedAction
end Wormholes
