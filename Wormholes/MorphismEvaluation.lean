module

public import Wormholes.MorphismDiagrams
public import Wormholes.TransferCriteria

/-!
# The matrix determined by a morphism and the trace pairing

Given the pairs (M,g) of `MorphismDiagrams` and an arbitrary
morphism f, `eval` gives the matrix N in the span of the first
components characterized by

    tr(M†N) = ⟨g | f⟩

for each pair (M,g). This amounts to orthogonal projection onto
the span of the corresponding morphisms, followed by the isometry
of `GramMatch`. The resulting N is independent of the decomposition
into sectors. No fiber functor has been chosen at this stage.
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

namespace MatrixMorphismPair

def Evaluates (x : X.HSProjector) (s : Submodule ℂ (MatrixMorphismPair X Y I J))
    (f : X ⟶ Y) (m : Matrix J I ℂ) : Prop :=
  (∃ g, (m,g) ∈ s) ∧ ∀ p ∈ s, (p.1ᴴ * m).trace = inner ℂ (x.outKet p.2) (x.outKet f)

theorem Evaluates.unique {x : X.HSProjector} {s : Submodule ℂ (MatrixMorphismPair X Y I J)}
    {f : X ⟶ Y} {m n : Matrix J I ℂ} (hm : Evaluates x s f m)
    (hn : Evaluates x s f n) : m = n := by
  obtain ⟨a,ha⟩ := hm.1
  obtain ⟨b,hb⟩ := hn.1
  have he := (hm.2 _ (s.sub_mem ha hb)).trans (hn.2 _ (s.sub_mem ha hb)).symm
  rw [← sub_eq_zero, ← Matrix.trace_conjTranspose_mul_self_eq_zero_iff,
    Matrix.mul_sub, Matrix.trace_sub]
  exact sub_eq_zero.mpr he

end MatrixMorphismPair

namespace MorphismDiagrams

variable {ι : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {E : ι → Type*}
  [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  (diagrams : MorphismDiagrams X E x) (cylinders : bordisms.CylinderSemigroup)
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ i, sectors.Resolution (X i))

def eval (i j : ι) : (X j ⟶ X i) →ₗ[ℂ] Matrix (E i) (E j) ℂ :=
  ((diagrams.matrix cylinders hi T).transfer i j).comp ((T j).decomposition.operator cylinders
    (T i).decomposition)

theorem evaluates (i j) (f : X j ⟶ X i) :
    MatrixMorphismPair.Evaluates (x j) (diagrams.hom i j) f (diagrams.eval cylinders hi T i j f) := by
  let m := (T j).decomposition.operator cylinders (T i).decomposition f
  let p := (diagrams.matrix cylinders hi T).project i j m
  constructor
  · obtain ⟨a,ha,he⟩ := (diagrams.matrix_mem_iff cylinders hi T i j p.val).mp p.property
    refine ⟨a.2,?_⟩
    change (p.val.1,a.2) ∈ diagrams.hom i j
    rw [← he]
    exact ha
  · intro a ha
    have he := (diagrams.matrix cylinders hi T).transfer_pairing i j m
      (a.1,(T j).decomposition.operator cylinders (T i).decomposition a.2)
      ((diagrams.matrix_mem_iff cylinders hi T i j _).mpr ⟨a,ha,rfl⟩)
    exact he.trans ((T j).operator_pairing cylinders hi (x j) (x i) (T i).decomposition a.2 f)

theorem eval_independent {sectors' : SectorRepresentatives bordisms partitionFunction traceFolds}
    (hi' : sectors'.IntegralSectorDimensions cylinders) (T' : ∀ i, sectors'.Resolution (X i))
    (i j) (f : X j ⟶ X i) :
    diagrams.eval cylinders hi T i j f = diagrams.eval cylinders hi' T' i j f :=
  (diagrams.evaluates cylinders hi T i j f).unique (diagrams.evaluates cylinders hi' T' i j f)

end MorphismDiagrams
end Wormholes.TracePairingData
