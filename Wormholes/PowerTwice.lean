module

public import Wormholes.DoublePower
public import Wormholes.PrefixSlice

/-!
# Iterating the positive prefix on powers

Prefixing commutes with repeating labels and changing bases by
permutations. Applying this to the degree shift gives the full second
extension, including the mixed hom spaces between its copies.
-/

@[expose] public noncomputable section
open CategoryTheory Matrix
open scoped Classical Kronecker

namespace Wormholes.TracePairingData

universe u

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets}

namespace MorphismDiagrams.Prefix

variable {ι κ σ : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {E : ι → Type u}
  [∀ j, Fintype (E j)] {x : ∀ j, (X j).HSProjector} {diagrams₁ : MorphismDiagrams X E x}
  {V : ProjectorImage bordisms partitionFunction traceFolds} {v : V.HSProjector} {B : Type u} [Fintype B]
  {symmetricLaws : boundaryOps.SymmetricLaws} (A : diagrams₁.Prefix symmetricLaws v B) (f : κ → ι)
  {E' : κ → Type u} [∀ j, Fintype (E' j)] (e : ∀ j, E (f j) ≃ E' j)

def extendEquiv (B : Type u) : ∀ j, joinIx E (fun i => B × E i) (Sum.map f f j) ≃
    joinIx E' (fun i => B × E' i) j
  | .inl j => e j
  | .inr j => Equiv.prodCongr (Equiv.refl B) (e j)

set_option maxHeartbeats 600000 in
/-- Repeat the same labels and coordinate changes on both halves of a prefix. -/
def reindex : (diagrams₁.reindex f e).Prefix symmetricLaws v B where
  system := (A.system.reindex (Sum.map f f) (extendEquiv f e B)).regroup
  base i j := by
    apply Submodule.ext
    intro p
    change (p.1.submatrix (e i) (e j), p.2) ∈ A.system.hom (.inl (f i)) (.inl (f j)) ↔
      (p.1.submatrix (e i) (e j), p.2) ∈ diagrams₁.hom (f i) (f j)
    rw [A.base]
    rfl
  pad := by
    intro i j p hp
    exact A.pad (i := f i) (j := f j) (p.1.submatrix (e i) (e j), p.2) hp
  close := by
    intro i j p hp
    exact A.close (i := f i) (j := f j)
      (p.1.submatrix (Equiv.prodCongr (Equiv.refl B) (e i))
        (Equiv.prodCongr (Equiv.refl B) (e j)), p.2) hp

set_option maxHeartbeats 600000 in
/-- Transport a prefix while retaining the pointwise definition of each hom. -/
def relabel (Y : ι → ProjectorImage bordisms partitionFunction traceFolds) (y : ∀ j, (Y j).HSProjector)
    (h : ∀ j, X j = Y j) (hx : ∀ j, ((h j) ▸ x j : (Y j).HSProjector) = y j) :
    (diagrams₁.relabel Y y h hx).Prefix symmetricLaws v B := by
  refine ⟨A.system.relabel _ _
    (by intro j; cases j with
        | inl j => exact h j
        | inr j => exact congrArg (symmetricLaws.prod V) (h j)) ?_, ?_, ?_, ?_⟩
  all_goals
    have he := funext h
    subst Y
    have hf : x = y := by funext j; exact hx j
    subst y
  · intro j; cases j <;> rfl
  · exact A.base
  · intro i j; exact A.pad (i := i) (j := j)
  · intro i j; exact A.close (i := i) (j := j)

variable {Y : κ ⊕ σ → ProjectorImage bordisms partitionFunction traceFolds} {C : κ ⊕ σ → Type u}
  [∀ j, Fintype (C j)] {y : ∀ j, (Y j).HSProjector} {diagrams₂ : MorphismDiagrams Y C y}
  (T : diagrams₂.Prefix symmetricLaws v B)

/-- Expose the two label summands on both sides of a prefix. -/
def regroup : diagrams₂.regroup.Prefix symmetricLaws v B :=
  T.relabel _ _ (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl)

end MorphismDiagrams.Prefix

namespace BoundaryOps.SymmetricLaws

variable (symmetricLaws : boundaryOps.SymmetricLaws) (sectors : SectorRepresentatives bordisms
  partitionFunction traceFolds) (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

set_option maxHeartbeats 1500000

def powerTwice : (symmetricLaws.powerPrefix sectors twistLaws i).system.Prefix symmetricLaws ((sectors.rep
    i).hsProjector cylinders (sectors.minimal i))
    (Fin (sectors.d cylinders i)) :=
  ((symmetricLaws.powerPrefix sectors twistLaws i).reindex prefixDegree (prefixEquiv (sectors.d cylinders
    i))).regroup

theorem powerTwice_inl (m n : ℕ) :
    (symmetricLaws.powerTwice sectors twistLaws i).slice.hom (.inl m) (.inl n) =
      (symmetricLaws.powerPrefix sectors twistLaws i).slice.hom m n :=
  Submodule.ext fun _ => Iff.rfl

theorem powerTwice_hom (m n : ℕ) :
    (symmetricLaws.powerTwice sectors twistLaws i).slice.hom (.inr m) (.inr n) =
      (symmetricLaws.doublePower sectors twistLaws i).system.hom m n :=
  Submodule.ext fun _ => Iff.rfl

theorem powerTwice_swap (n : ℕ) :
    (symmetricLaws.sign twistLaws sectors i • matrixHeadSwap (Fin (sectors.d cylinders i))
      (Fin (sectors.d cylinders i))
      (Fin n → Fin (sectors.d cylinders i)),
      (symmetricLaws.headSwap ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
        ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
        (symmetricLaws.powerHSProjector sectors i n)).hom) ∈ (symmetricLaws.powerTwice sectors twistLaws
          i).slice.hom (.inr n) (.inr n) := by
  rw [symmetricLaws.powerTwice_hom]
  exact (symmetricLaws.doublePower sectors twistLaws i).swap n

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
