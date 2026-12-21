module

public import Wormholes.SectorDecompositionTrace
public import Wormholes.TracedAction

/-!
# Computing the same trace in two ways

In the proof of (9.11) the permutation of n copies of μ acts on
μ^⊗n and on (ℂ^{d_μ})^⊗n. We compare these actions before
choosing any tensorator. The equality used here is the equality
of their Hilbert–Schmidt inner products, expressed for arbitrary
families of matrices and morphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical ComplexOrder

open Matrix

variable {X Y : ProjectorImage bordisms partitionFunction traceFolds} {I J : Type*} [Fintype I] [Fintype J]

/-- A matrix ℂ^I → ℂ^J together with a morphism X → Y between
images of projectors. Later I and J index bases of tensor powers. -/
abbrev MatrixMorphismPair (X Y : ProjectorImage bordisms partitionFunction traceFolds) (I J : Type*) :=
  Matrix J I ℂ × (X ⟶ Y)

/-- Equality of tr(M†N) with the inner product of the kets of the
corresponding morphisms f,g. Compare (7.36). -/
def GramMatch (x : X.HSProjector) (s : Set (MatrixMorphismPair X Y I J)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, (a.1ᴴ * b.1).trace = inner ℂ (x.outKet a.2) (x.outKet b.2)

namespace GramMatch

variable {x : X.HSProjector} {s : Set (MatrixMorphismPair X Y I J)}

theorem span (h : GramMatch x s) :
    GramMatch x (Y := Y) (I := I) (J := J) (Submodule.span ℂ s : Set (MatrixMorphismPair X Y I J)) := by
  intro a ha b hb
  change a ∈ Submodule.span ℂ s at ha
  change b ∈ Submodule.span ℂ s at hb
  induction ha using Submodule.span_induction with
  | mem a ha =>
    induction hb using Submodule.span_induction with
    | mem b hb => exact h a ha b hb
    | zero => simp
    | add b c _ _ hb hc => simp [Matrix.mul_add, inner_add_right, hb, hc]
    | smul r b _ hb => simp [Matrix.mul_smul, inner_smul_right, hb]
  | zero => simp
  | add a c _ _ ha hc => simp [Matrix.add_mul, inner_add_left, ha, hc]
  | smul r a _ ha => simp [Matrix.smul_mul, inner_smul_left, ha]

theorem faithful (h : GramMatch x s) (p : MatrixMorphismPair X Y I J) (hp : p ∈ s) :
    p.1 = 0 ↔ p.2 = 0 := by
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, h p hp p hp, inner_self_eq_zero]
  exact ⟨fun he => x.outKet_injective (he.trans x.outKet_zero.symm), by intro he; rw [he]; rfl⟩

theorem operator (h : GramMatch x s) {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (cylinders : bordisms.CylinderSemigroup)
    (hi : sectors.IntegralSectorDimensions cylinders) (y : Y.HSProjector) (resolution : sectors.Resolution X)
      (V : sectors.SectorDecomposition Y)
    (p q : MatrixMorphismPair X Y I J) (hp : p ∈ s) (hq : q ∈ s) :
    (p.1ᴴ * q.1).trace =
      ((resolution.decomposition.operator cylinders V p.2)ᴴ * resolution.decomposition.operator cylinders V
        q.2).trace :=
  (h _ hp _ hq).trans (resolution.operator_pairing cylinders hi x y V _ _).symm

end GramMatch

namespace ProjectorImage.TracedAction

variable {B : Type*} [Group B] {M : MatrixAction B I} (a : X.TracedAction M)

def pairs : Set (MatrixMorphismPair X X I I) := Set.range (fun g => (M.mat g, a.act g))

theorem gramMatch (cylinders : bordisms.CylinderSemigroup) : GramMatch a.hsProjector a.pairs := by
  rintro _ ⟨g,rfl⟩ _ ⟨k,rfl⟩
  change ((M.mat g)ᴴ * M.mat k).trace =
    inner ℂ (a.hsProjector.outKet (a.act g)) (a.hsProjector.outKet (a.act k))
  rw [M.dagger, ← M.mul, a.trace, a.mul, ← a.dagger]
  change inner ℂ a.hsProjector.ket (a.hsProjector.outKet (a.act k ≫ imageDagger partitionFunction traceFolds
    (a.act g))) = _
  rw [a.hsProjector.outKet_comp cylinders a.hsProjector, a.hsProjector.outKet_dagger cylinders a.hsProjector,
    ← compose_adjoint, ContinuousLinearMap.adjoint_inner_right, a.hsProjector.outKet_compose_ket cylinders]

end ProjectorImage.TracedAction
end Wormholes.TracePairingData
