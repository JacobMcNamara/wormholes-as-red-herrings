module

public import Wormholes.SourceCylinderGerm
public import Wormholes.SourceUnsplit
public import Wormholes.SourceWholeLimit

/-!
# Theorem 1.1 of McNamara and Wang, *Wormholes as red herrings*

The input is ζ on closed 𝓧-manifolds satisfying Axioms 4.1–4.5.
`Wormholes.Source.theorem_1_1` has the following conclusions, in
`HigherSheaf.UnitaryGeometry.Conclusion`.

* (a) `existence` constructs a unitary functorial QFT (Definition
  4.6) on the same 𝓧-bordisms, with partition function ζ.
* (b) `uniqueness` gives a unitary isomorphism between any two
  such QFTs. This isomorphism need not be unique.
* (c) `invariance` identifies the closed span of states prepared by
  Euclidean 𝓧-manifolds with boundary B with the G-invariant subspace
  of the full Hilbert space ℋ̃_B, including for disconnected B.

## Reading the hypotheses

`X` is the sheaf 𝓧 of §3.1. `topologies` gives the topology on
𝓧-structures, separable on compact manifolds. It also makes precise
the continuity of gluing used in the proof of Proposition B.4.
See `SourceTopology.descent` for the exact local-to-global condition.

`geometry` specifies conjugation, the admissible Hermitian structures
ρ_B, naturality of θ across all bordisms and the chosen local time
translations with their continuity near zero (§§3.2–3.2.1). The proof
builds the bordism category and the cylinders (3.22) from these data.

We use the approved Pin⁺ convention throughout. Suppressing the
identifications of double duals and double conjugates, the formulas are
ρ_{B̄^∨} ∘ ρ_B = id_B and (ρ_{B̄}^∨)⁻¹ ∘ ρ_B = θ_B.
See `docs/Statement.md` for the corrections to arXiv:2607.01322v1.

## Further conclusions

`CanonicalLaws` includes spin–statistics, the Koszul symmetry and
the antiunitary 𝒯̂_B of (4.11). The expansion (5.13) of the
thermofield double state |TFD_β⟩ = |C_B(β/2)⟩ at any one β > 0
determines 𝒯̂_B. For one embedded
hypersurface with any number of components see `fixed_hypersurface`
and `tendsto_whole`. The theorem `SameGerms.cylinders` proves that
the cylinders are independent of the representative chosen for the
germ of the time translations.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open scoped Manifold

universe uManifold uSource uBoundary uState uOtherState uSum uTarget uMorphism

/-- Theorem 1.1(a)–(c). The two QFTs in (b) may use Hilbert spaces
in different universes. The sizes of direct sums in the baby universe
category and of the target of its universal property are independent. -/
theorem theorem_1_1 {d : ℕ} (X : HigherSheaf.{uManifold,0,0,uSource} (𝓡 d))
    (topologies : X.SourceTopology.{uManifold,0,0,uSource,uBoundary})
    (geometry : HigherSheaf.UnitaryGeometry (halfSpace d) topologies)
    (ζ : X.Closed → ℂ) (hζ : geometry.Axioms ζ) :
    geometry.Conclusion.{uManifold,0,0,uSource,uBoundary,uState,uOtherState,uSum,uTarget,uMorphism} hζ :=
  geometry.theorem_1_1 hζ

-- The verified standalone application also prints this definition by its
-- original name. Both names resolve to the same Lean declaration.
namespace SmoothStack.FieldTopology
export XStructureTopology (ContinuousDescent)
end SmoothStack.FieldTopology

end Wormholes.Source
