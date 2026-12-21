module

public import Bosonization.TensorPresentation
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.Module
import TauCeti.CategoryTheory.Monoidal.Linear

/-!
# The parity correction in either tensor factor

The even and odd parts of the first factor give the same correction as
the even and odd parts of the second. Bilinearity identifies both with
the identity minus twice the tensor of the two odd parts.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes.TensorPresentation

variable {K : Type*} [Category* K] [Preadditive K] [Linear ℂ K]
  (T : TensorPresentation K) (v : @MonoidalPreadditive K _ _ T.monoidal)
  (w : @MonoidalLinear ℂ _ K _ _ _ T.monoidal v)

private def pairEnd (X Y : K) :
    (X ⟶ X) →ₗ[ℂ] (Y ⟶ Y) →ₗ[ℂ] (T.obj X Y ⟶ T.obj X Y) := by
  let : MonoidalCategory K := T.monoidal
  let : MonoidalPreadditive K := v
  let : MonoidalLinear ℂ K := w
  exact LinearMap.mk₂ ℂ (fun f g => f ⊗ₘ g) MonoidalPreadditive.add_tensor smul_tensorHom
    MonoidalPreadditive.tensor_add tensorHom_smul

variable (t p n : ∀ X : K, X ⟶ X)
  (hp : ∀ X, p X = (2 : ℂ)⁻¹ • (𝟙 X + t X))
  (hn : ∀ X, n X = (2 : ℂ)⁻¹ • (𝟙 X - t X))

include w hp hn

theorem boson_balance (X Y : K) :
    T.map (p X) (𝟙 Y) + T.map (n X) (t Y) =
      T.map (𝟙 X) (p Y) + T.map (t X) (n Y) := by
  let b := pairEnd T v w X Y
  change b (p X) (𝟙 Y) + b (n X) (t Y) = b (𝟙 X) (p Y) + b (t X) (n Y)
  simp only [hp, hn, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply]
  module

theorem boson_correction (X Y : K) :
    T.map (p X) (𝟙 Y) + T.map (n X) (t Y) =
      𝟙 (T.obj X Y) - (2 : ℂ) • T.map (n X) (n Y) := by
  let b := pairEnd T v w X Y
  rw [← T.id X Y]
  change b (p X) (𝟙 Y) + b (n X) (t Y) = b (𝟙 X) (𝟙 Y) - (2 : ℂ) • b (n X) (n Y)
  simp only [hp, hn, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply]
  module

end Wormholes.TensorPresentation

namespace Bosonization.TensorPresentation

export Wormholes.TensorPresentation (boson_balance boson_correction)

end Bosonization.TensorPresentation
