module

public import Wormholes.BUTraceCompression

/-!
# Linear functionals determined by positive endomorphisms

The positive cone spans the complex endomorphism algebra. The canonical
linear identification with the categorical hom space transfers this
uniqueness statement to arbitrary linear functionals on that space.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

open scoped EndOrder

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
    {X : CBU.{w} bordisms partitionFunction traceFolds}

theorem linear_ext_positive (p q : (X ⟶ X) →ₗ[ℂ] ℂ)
    (h : ∀ f : X ⟶ X, 0 ≤ End.of f → p f = q f) : p = q := by
  let e : End X ≃ₗ[ℂ] (X ⟶ X) := End.linearEquiv
  have he : p.comp e.toLinearMap = q.comp e.toLinearMap :=
    LinearMap.ext_on (CStarAlgebra.span_nonneg (A := End X)) fun f hf => h f.asHom hf
  exact LinearMap.ext fun f => DFunLike.congr_fun he (End.of f)

end Wormholes.TracePairingData.CBU
