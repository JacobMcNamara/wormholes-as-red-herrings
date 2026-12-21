module

public import Wormholes.BUIncoming
public import Wormholes.BUOrthonormal
public import Wormholes.OrthogonalHilbertPairs
public import TauCeti.Analysis.InnerProductSpace.Category

/-!
# The Hilbert space-valued inner product ⟨⟨X | Y⟩⟩

Use (7.54) to write ⟨⟨X | Y⟩⟩ as ⨁_μ Hom(μ,Y) ⊗ Hom(X,μ).
The adjoint identifies Hom(X,μ) with the conjugate of Hom(μ,X).
For X = A and Y = B this is the last expression of (7.58), with
the two half-ER bridges ordered as ℋ_B^μ ⊗ ℋ_{Ā}^{μ̄}.
The completion here is the Hilbert direct sum over μ.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace Wormholes.TracePairingData.CBU

universe w u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X X' Y Y' V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

/-- ⟨⟨X | μ⟩⟩, the space of morphisms X → μ with its Hilbert space structure. -/
abbrev incomingSectorHilbert (i : sectors.Index) (X : CBU.{w} bordisms partitionFunction traceFolds) :=
  (incoming (sector_simple.{w} sectors cylinders i) X).space

/-- The Hilbert space-valued inner product ⟨⟨X | Y⟩⟩ in (7.51)–(7.52). -/
abbrev Overlap (X Y : CBU.{w} bordisms partitionFunction traceFolds) :=
  lp (fun i => HilbertTensor (sectorHilbert sectors cylinders i Y) (incomingSectorHilbert sectors cylinders
    i X)) 2

namespace Overlap

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 60000

/-- Two half-ER bridges in a single summand of (7.58). -/
def pure (i : sectors.Index) (y : sectorHilbert sectors cylinders i Y)
    (x : incomingSectorHilbert sectors cylinders i X) :
    Overlap sectors cylinders X Y :=
  lp.single 2 i (HilbertTensor.pure y x)

theorem norm_pure (i : sectors.Index) (y : sectorHilbert sectors cylinders i Y)
    (x : incomingSectorHilbert sectors cylinders i X) :
    ‖pure sectors cylinders i y x‖ = ‖y‖ * ‖x‖ := by
  rw [pure, lp.norm_single (by norm_num), HilbertTensor.pure_apply,
    UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul]

theorem inner_pure (i : sectors.Index) (y y' : sectorHilbert sectors cylinders i Y)
    (x x' : incomingSectorHilbert sectors cylinders i X) :
    inner ℂ (pure sectors cylinders i y x) (pure sectors cylinders i y' x') = inner ℂ y y' * inner ℂ x x' := by
  rw [pure, pure, lp.inner_single_left, lp.single_apply_self, HilbertTensor.pure_inner]

theorem orthogonal {i j : sectors.Index} (h : i ≠ j) (y : sectorHilbert sectors cylinders i Y)
    (x : incomingSectorHilbert sectors cylinders i X) (y' : sectorHilbert sectors cylinders j Y)
      (x' : incomingSectorHilbert sectors cylinders j X) :
    inner ℂ (pure sectors cylinders i y x) (pure sectors cylinders j y' x') = 0 := by
  rw [pure, pure, lp.inner_single_left, lp.single_apply_ne _ _ _ h, inner_zero_right]

theorem dense (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (Submodule.span ℂ (Set.range (singlePureTensor
      (fun i => sectorHilbert sectors cylinders i Y) (fun i => incomingSectorHilbert sectors cylinders i
        X)))).topologicalClosure = ⊤ :=
  singlePureTensor_dense (fun i => sectorHilbert sectors cylinders i Y) (fun i =>
    incomingSectorHilbert sectors cylinders i X)

/-- The overlap as an object of the Hilbert category. -/
abbrev space (X Y : CBU.{w} bordisms partitionFunction traceFolds) : HilbertCat.{0,max w v r} ℂ :=
  HilbertCat.of ℂ (Overlap sectors cylinders X Y)

end Overlap
end Wormholes.TracePairingData.CBU
