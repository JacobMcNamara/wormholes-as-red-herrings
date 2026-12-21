module

public import Wormholes.BUFiniteTrace
public import Wormholes.BUPositiveSpan
public import Wormholes.BUTraceTensor

/-!
# Uniqueness and multiplicativity of the linear trace

Extend the multiplicative identity on the positive cones separately
in each variable. The argument applies to all complex endomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

open scoped EndOrder

variable (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)

theorem finiteTrace_unique (p : (X ⟶ X) →ₗ[ℂ] ℂ)
    (hp : ∀ f : X ⟶ X, 0 ≤ End.of f → p f = ((positiveTrace cylinders f).toReal : ℂ)) :
    p = finiteTrace symmetricLaws unitorLaws hx :=
  linear_ext_positive _ _ fun f hf => (hp f hf).trans (finiteTrace_positive symmetricLaws unitorLaws hx hf).symm

private theorem finiteTrace_tensor_pos (hxy : IsFiniteDimensional cylinders (X ⊠ Y))
    (f : X ⟶ X) {g : Y ⟶ Y} (hg : 0 ≤ End.of g) :
    finiteTrace symmetricLaws unitorLaws hxy (f ⊠ₘ g) = finiteTrace symmetricLaws unitorLaws hx f * finiteTrace
      symmetricLaws unitorLaws hy g := by
  let p := (finiteTrace symmetricLaws unitorLaws hxy).comp (tensorMapLinearLeft
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
    (X := X) (X' := X) g)
  let q := (finiteTrace symmetricLaws unitorLaws hy g) • (finiteTrace symmetricLaws unitorLaws hx)
  have hp : p = q := by
    apply linear_ext_positive
    intro a ha
    change finiteTrace symmetricLaws unitorLaws hxy (a ⊠ₘ g) = finiteTrace symmetricLaws unitorLaws hy g *
      finiteTrace symmetricLaws unitorLaws hx a
    rw [finiteTrace_positive symmetricLaws unitorLaws hxy (tensorMap_nonneg symmetricLaws ha hg),
      finiteTrace_positive symmetricLaws unitorLaws hx ha,
      finiteTrace_positive symmetricLaws unitorLaws hy hg, positiveTrace_tensor symmetricLaws ha hg,
        ENNReal.toReal_mul,
      Complex.ofReal_mul, mul_comm]
  rw [mul_comm]
  exact DFunLike.congr_fun hp f

theorem finiteTrace_tensor (hxy : IsFiniteDimensional cylinders (X ⊠ Y)) (f : X ⟶ X) (g : Y ⟶ Y) :
    finiteTrace symmetricLaws unitorLaws hxy (f ⊠ₘ g) = finiteTrace symmetricLaws unitorLaws hx f * finiteTrace
      symmetricLaws unitorLaws hy g := by
  let p := (finiteTrace symmetricLaws unitorLaws hxy).comp (tensorMapLinearRight
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
    (Y := Y) (Y' := Y) f)
  let q := (finiteTrace symmetricLaws unitorLaws hx f) • (finiteTrace symmetricLaws unitorLaws hy)
  have hp : p = q := by
    apply linear_ext_positive
    intro b hb
    change finiteTrace symmetricLaws unitorLaws hxy (f ⊠ₘ b) = finiteTrace symmetricLaws unitorLaws hx f *
      finiteTrace symmetricLaws unitorLaws hy b
    exact finiteTrace_tensor_pos symmetricLaws unitorLaws hx hy hxy f hb
  exact DFunLike.congr_fun hp g

end Wormholes.TracePairingData.CBU
