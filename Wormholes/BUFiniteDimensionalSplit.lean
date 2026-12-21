module

public import Wormholes.BUFiniteDimensional
public import Wormholes.BUProjectorTrace
public import Wormholes.BUTraceSum

/-!
# Projection splittings and finite sums in the finite subcategory

The range of a self-adjoint idempotent has dimension at most the
dimension of its ambient object. Its inclusion and retraction therefore
give a splitting within the full subcategory. Finite orthogonal sums
also remain in this subcategory by additivity of dimension.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {cylinders :
    bordisms.CylinderSemigroup}
  {κ : Type w}

/-- Finite sums of finite-dimensional objects have finite dimension. -/
theorem IsFiniteDimensional.sum [Finite κ] (A : κ → CBU.{w} bordisms partitionFunction traceFolds)
    (hA : ∀ i, IsFiniteDimensional cylinders (A i)) : IsFiniteDimensional cylinders (CBU.sum A) := by
  let _ := Fintype.ofFinite κ
  rw [IsFiniteDimensional, dimension_sum, tsum_fintype]
  exact (ENNReal.sum_lt_top.mpr fun i _ => lt_top_iff_ne_top.mpr (hA i)).ne

namespace CBUfd

/-- The orthogonal sum inherited from the completed category, including
the empty sum. -/
def sum [Finite κ] (A : κ → CBUfd.{w} cylinders partitionFunction traceFolds) :
    CBUfd.{w} cylinders partitionFunction traceFolds :=
  ⟨CBU.sum (fun i => (A i).obj),
    IsFiniteDimensional.sum _ (fun i => (A i).property)⟩

/-- The arrows of this splitting belong to the finite full subcategory. -/
theorem splits {X : CBUfd.{w} cylinders partitionFunction traceFolds} (p : X ⟶ X)
    (hi : p ≫ p = p) (hs : dagger p.hom = p.hom) :
    ∃ (Y : CBUfd.{w} cylinders partitionFunction traceFolds) (i : Y ⟶ X) (r : X ⟶ Y),
      i ≫ r = 𝟙 Y ∧ r ≫ i = p ∧ dagger i.hom = r.hom := by
  have hp : p.hom ≫ p.hom = p.hom := congrArg (fun f : X ⟶ X => f.hom) hi
  obtain ⟨Y,i,r,hY,hp',hd⟩ := CBU.splits p.hom hp hs
  have hf : IsFiniteDimensional cylinders Y :=
    IsFiniteDimensional.of_isometry X.property i (by rw [hd, hY])
  let Y' : CBUfd.{w} cylinders partitionFunction traceFolds := ⟨Y,hf⟩
  exact ⟨Y', ObjectProperty.homMk i, ObjectProperty.homMk r,
    ObjectProperty.hom_ext _ hY, ObjectProperty.hom_ext _ hp', hd⟩

end CBUfd
end Wormholes.TracePairingData.CBU
