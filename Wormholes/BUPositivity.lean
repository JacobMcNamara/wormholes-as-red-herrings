module

public import Wormholes.BUEnd
public import WStar.Positivity
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Positivity of f† ∘ f in 𝒞_BU

Write X as the image of a projection on Y. On ⟨⟨A | Y⟩⟩ the identity
of X acts as this projection. As A varies, these representations
of End(X) are jointly faithful and detect positivity. Apply this
to f† ∘ f for any morphism f with source X.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X : CBU.{w} bordisms partitionFunction traceFolds}

/-- The representation of End(X) on ⟨⟨A | Y⟩⟩, which need not be unital. -/
def endAt (X : CBU.{w} bordisms partitionFunction traceFolds) (A : Obj) :
    End X →⋆ₙₐ[ℂ] (X.ambient.overlapSpace A →L[ℂ] X.ambient.overlapSpace A) where
  toFun f := f.asHom.val.val A
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- Equality in End(X) can be checked on ⟨⟨A | Y⟩⟩ for all A. -/
theorem endAt_ext (X : CBU.{w} bordisms partitionFunction traceFolds) (f g : End X)
    (h : ∀ A, endAt X A f = endAt X A g) : f = g :=
  End.ext (hom_ext (BUSum.arrow_ext fun A => DFunLike.congr_fun (h A)))

namespace EndOrder

/-- The spectral order of the endomorphism C*-algebra. -/
scoped instance endPartialOrder (X : CBU.{w} bordisms partitionFunction traceFolds) : PartialOrder (End X) :=
  CStarAlgebra.spectralOrder (End X)

scoped instance endStarOrderedRing (X : CBU.{w} bordisms partitionFunction traceFolds) : StarOrderedRing
    (End X) :=
  CStarAlgebra.spectralOrderedRing (End X)

end EndOrder

open scoped EndOrder

/-- Positivity in the endomorphism algebra gives a dagger square in the category. -/
theorem exists_square_of_nonneg {f : X ⟶ X} (hf : 0 ≤ End.of f) :
    ∃ a : X ⟶ X, f = a ≫ dagger a := by
  obtain ⟨b,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf
  exact ⟨b.asHom, congrArg End.asHom hb⟩

/-- The endomorphism f† ∘ f is positive in the spectral order on End(X). -/
theorem nonneg_dagger_square {Y : CBU.{w} bordisms partitionFunction traceFolds} (b : X ⟶ Y) :
    0 ≤ End.of (b ≫ dagger b) := by
  apply (WStar.nonneg_iff_of_faithful_family (endAt X) (endAt_ext X) _).mpr
  intro A
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self (b.val.val A))

end Wormholes.TracePairingData.CBU
