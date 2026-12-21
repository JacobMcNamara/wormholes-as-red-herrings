# Bosonization

[Contents](../README.md) · [All eight libraries](../Examples/README.md) · [`import Bosonization`](../Bosonization.lean) · [Example](../Examples/Bosonization.lean)

A natural monoidal involution gives a new symmetry on a complex-linear
symmetric monoidal category with bilinear tensor product. The
[examples](../Examples/Bosonization.lean) check the minus sign on
two odd objects and the unchanged braiding for trivial parity.

## Inputs and results

For an existing Mathlib category, [`Bosonization.symmetry t hn hi hm`](Mathlib.lean)
returns a `SymmetricCategory` on the **same** monoidal instance. Supply a natural
family of endomorphisms $t$, its pointwise square $t_X^2=1$, and
$t_{X\otimes Y}=t_X\otimes t_Y$. No choice of eigenspaces is needed.
Writing $p_X^\pm=(1\pm t_X)/2$, the correction applied **before** the original
exchange is

$$
  p_X^+\otimes 1 + p_X^-\otimes t_Y
  =1-2p_X^-\otimes p_Y^-.
$$

`symmetry_hom` gives the first expression. The second is
`TensorPresentation.exchangeSign_eq` in the explicit presentation.

| Module under `Bosonization` | Role |
| --- | --- |
| [TensorPresentation](TensorPresentation.lean) and [Mathlib](Mathlib.lean) | Package both tensor arguments simultaneously, or start with Mathlib instances via `ofSymmetric`. Whiskers in the presentation are tensors with identities by definition. |
| [ParityProjectors](ParityProjectors.lean) | Naturality and orthogonal idempotents. Here orthogonality means both composites vanish. |
| [Balance](Balance.lean) and [ExchangeSign](ExchangeSign.lean) | Equal formulas for the sign, involutivity and action on invariant pairs. |
| [Hexagon](Hexagon.lean) and [SymmetryOfForward](SymmetryOfForward.lean) | Prove the forward hexagon and derive the reverse one from involutivity. |
| [Symmetry](Symmetry.lean) | `bosonSymmetric` assembles the symmetry. `bosonized_twice` recovers the original exchange. `exchangeSign_on_pair` also takes the unit equation. |
| [Functor](Functor.lean) | `exchange_iff_image_sign` transports the sign through an additive complex-linear strong monoidal functor. It takes the correction formula and its square and relates the two exchange equations. |

## Use in the formalization

In the [integrality argument](../docs/Reconstruction.md#dimensions-and-tensorators)
for (9.8), Lean uses the [sign character on tensor powers](../Wormholes/ProjectorPermutation.lean#L118-L134)
of an odd simple object. This step uses the symmetry in (9.7)
on those powers alone.

The [construction on the entire baby universe category](../Wormholes/BUCompletedBosonization.lean)
uses the completed twist as the involution. The proof of `bosonSign_eq` uses the general
correction formula directly. [Graded exchange](../Wormholes/BUGradedExchange.lean)
and [its braided specialization](../Wormholes/BUDerivedGradedExchange.lean)
apply the functor result. See [`bosonSwap_sign` and `bosonSwap_repeat`](../Wormholes/BUCompletedBosonization.lean#L85-L92)
for the relation between the two symmetries.

The declarations in `Bosonization.TensorPresentation` are also available
in `Wormholes.TensorPresentation`, where dot notation applies to the
pairing and conjugation operations.

## Tensor products and grading

The construction uses `MonoidalCategory.ofTensorHom`, `SymmetricCategory`, `MonoidalPreadditive`,
`MonoidalLinear` and `Functor.LaxMonoidal.μ_natural`. Mathlib's
`MonoidalCategory.tensorIso` tensors isomorphisms.
The braiding in `CategoryTheory.GradedObject.Braiding` acts by the base
braiding on summands. Its hypotheses require an explicit grading.

Tau Ceti's scalar laws in `CategoryTheory.Monoidal.Linear` (`smul_tensorHom`, `tensorHom_smul`)
give the bilinearity used in `Balance` and `Mathlib`.
The Koszul braidings in `Algebra.Homology.Monoidal.Braiding` and
`Algebra.Homology.Monoidal.KoszulBraiding` use the same sign on pairs of
homogeneous degrees in cochain and chain complexes. Those constructions use
summands indexed by degrees.

[Checking the proof](../verification/README.md) · [Tau Ceti](../docs/TauCeti.md) · [Permission to reuse the code](../references/README.md#permission-to-reuse-the-code)
