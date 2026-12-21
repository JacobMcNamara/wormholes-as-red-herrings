# Spectral obstructions from moments

[Contents](../README.md) · [All eight libraries](../Examples/README.md) · [`import SpectralMoments`](../SpectralMoments.lean) · [Example](../Examples/SpectralMoments.lean)

To exclude a proposed singleton spectrum, it suffices to give
certain lower bounds on moments. The [examples](../Examples/SpectralMoments.lean)
apply the bounds to the identity, a shifted involution and pairs of
elements in a real algebra.

## From moments to a spectral bound

In [MomentSpectrum](MomentSpectrum.lean), let $q$ be a
bounded operator on a complex normed space and $\varphi$ a contractive
complex-linear functional on its operator algebra. Write
$m_n=\mathop{\mathrm{Re}}\varphi(q^n)$. Given $m_1\gt 0$ and
$m_n^2\le m_{2n}$ for every natural number $n$,
`SpectralMoments.le_gelfandRadius_of_doubling_moments` proves
$m_1\le\mathop{\mathrm{gelfandRadius}}(q)$ by taking roots along dyadic powers.

For commuting operators $A,B$ on a complex Banach space, take
$q=(B-rI)(A-rI)$. The same moment hypotheses imply
$`\sigma(A)\ne\{r\}`$ by `SpectralMoments.spectrum_ne_singleton_of_moments`.
Indeed, a singleton spectrum would force the shifted factor and hence
the commuting product to have radius zero. The shift $r$ may be any
real number, including zero. The moments supply the strict positivity.

## Obtaining the inequalities

[PairedMoments](PairedMoments.lean) begins in a real algebra.
For generators $(a_i,b_i)$ and a normalized real-linear functional $f$,
assume the mixed matrix $f(b_i a_j)$ is symmetric and positive semidefinite
on every finite family. If the real span of pairs contains $(1,1)$,
`SpectralMoments.pairSpan.variance` gives $f(a)^2\le f(ba)$ throughout the span.

`SpectralMoments.spectrum_ne_singleton_of_pairs` uses this with
$f=\mathop{\mathrm{Re}}\varphi$ for a unital contractive functional. The
span must contain products of generators. For the chosen pair $(A,B)$,
assume it commutes, its reversal belongs to the span and $\varphi(A)=0$.
The span then contains $(q^n,q^n)$, yielding the doubling inequalities.
The shifted pair gives $m_1\ge r^2$, enough for every **nonzero** real
shift. No involution on the ambient operator algebra is required.

## Use in Theorem 1.1(c)

For a nonzero vector $x$ in the fiber of a simple object
$\mu\ne\varnothing$, take $A=S_{x,x}$, the [slice](../docs/Reconstruction.md#unitary-isomorphism)
for a single QFT, $B$ the slice for $\widehat{\mathcal T}x$ and
$r=\lVert x\rVert^2$. The functional evaluates the image of the
projector onto the closed span of prepared states at $\varnothing$.
[Schur orthogonality](../Wormholes/SchurMoment.lean#L203-L214)
gives positivity and the [first moment](../Wormholes/SliceDetection.lean#L79-L92)
of $A$ vanishes.

[`SectorSpan`](../Wormholes/SectorSpan.lean) supplies the unit and
reversed pairs. [`InvariantStates`](../Wormholes/InvariantStates.lean#L68-L101)
proves closure on generator products and applies the
[paired moment bound](../Wormholes/PairedMoments.lean).
Excluding the singleton proves that $x$ is
[not invariant](../docs/Reconstruction.md#the-group-and-the-two-inclusions).

## Spectral radius

The proof uses Mathlib’s `tendsto_gelfandRadius`, `spectrum.spectralRadius_eq_gelfandRadius`,
`Commute.gelfandRadius_mul_le`, `spectrum.sub_singleton_eq`,
`Submodule.span_mul_span` and `Finsupp.mem_span_range_iff_exists_finsupp`.

Tau Ceti supplies `TauCeti.spectralRadius_eq_zero_iff_spectrum_subset_singleton_zero`
in `Analysis.Normed.Algebra.Spectrum`.

[Checking the proof](../verification/README.md) · [Tau Ceti](../docs/TauCeti.md) · [Permission to reuse the code](../references/README.md#permission-to-reuse-the-code)
