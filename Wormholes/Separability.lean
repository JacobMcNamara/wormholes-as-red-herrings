module

public import Wormholes.KernelContinuity
public import Wormholes.KernelEmbedding
public import Wormholes.TracePairingData

/-!
# Separability with countably many underlying topologies

In Proposition B.6 of arXiv:2607.01322v1 each underlying manifold type
has a separable parameter space of allowed sources. The preparation states
are continuous on each such parameter space. The lemma
`TopologicalSpace.IsSeparable.span` uses separability of the entire complex
scalar field, accounting for both real and imaginary coefficients.

The geometric countability of diffeomorphism types, separability of the
fixed-boundary parameter spaces and continuity of the geometric gluing
maps are explicit inputs. No common topology on the set of all labels
or continuity between different manifold types is required.
-/

public section
open TopologicalSpace

namespace Wormholes

variable {I : Type*} {σ : Type*} [Countable σ] {X : σ → Type*}
  [∀ a, TopologicalSpace (X a)] [∀ a, SeparableSpace (X a)]

namespace PositiveKernel
variable (K : PositiveKernel I)

/-- Continuity on one parameter space can be checked entirely on overlaps
between labels from that parameter space. -/
theorem continuous_ket_family {Y : Type*} [TopologicalSpace Y] (m : Y → I)
    (hc : Continuous fun p : Y × Y => K.value (m p.1) (m p.2)) :
    Continuous fun x => K.ket (m x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply K.tendsto_ket_of_overlap_tendsto
  · exact (hc.comp (continuous_id.prodMk continuous_id)).tendsto x
  · exact (hc.comp (continuous_id.prodMk continuous_const)).tendsto x

/-- A countable cover by separably parameterized families of fillings
gives a separable completed space of preparations. -/
theorem separableSpace_of_countable_families (m : ∀ a, X a → I)
    (hcover : ∀ i, ∃ a x, m a x = i)
    (hc : ∀ a, Continuous fun p : X a × X a => K.value (m a p.1) (m a p.2)) :
    SeparableSpace K.Hilbert := by
  have hs : IsSeparable (⋃ a, Set.range fun x => K.ket (m a x)) :=
    IsSeparable.iUnion fun a => isSeparable_range (K.continuous_ket_family (m a) (hc a))
  have hk : IsSeparable (Set.range K.ket) := by
    apply hs.mono
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, x, rfl⟩ := hcover i
    exact Set.mem_iUnion.mpr ⟨a, x, rfl⟩
  exact K.dense_span_ket.isSeparable_iff.mp hk.span

/-- In a possibly larger Hilbert realization the same hypotheses imply
separability of the closed preparation subspace. -/
theorem separable_preparedSubspace_of_countable_families
    (m : ∀ a, X a → I) (hcover : ∀ i, ∃ a x, m a x = i)
    (hc : ∀ a, Continuous fun p : X a × X a => K.value (m a p.1) (m a p.2))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : I → H) (hgram : ∀ i j, inner ℂ (v i) (v j) = K.value i j) :
    SeparableSpace (preparedSubspace v) := by
  let := K.separableSpace_of_countable_families m hcover hc
  rw [← range_realizationEmbedding K v hgram]
  have hsep := isSeparable_range (realizationEmbedding K v hgram).continuous
  exact hsep.separableSpace

end PositiveKernel

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} (partitionFunction : PartitionFunction reflection)

/-- Proposition B.6 at a fixed boundary, with the countability and topology
of its geometric source spaces supplied by the cover. -/
theorem PartitionFunction.separable_universal (B : Obj) (m : ∀ a, X a → reflection.Filling B)
    (hcover : ∀ i, ∃ a x, m a x = i)
    (hglue : ∀ a, Continuous fun p : X a × X a => reflection.overlap (m a p.1) (m a p.2)) :
    SeparableSpace (partitionFunction.kernel B).Hilbert := by
  apply (partitionFunction.kernel B).separableSpace_of_countable_families m hcover
  intro a
  exact partitionFunction.continuous_ζ.comp (hglue a)

/-- The same conclusion for parallel arrows, using the geometric trace
pairing of their underlying bordisms. -/
theorem TracePairingData.separable_homSpace (bordisms : TracePairingData reflection) (A B : Obj) (m : ∀ a,
    X a → bordisms.Hom A B)
    (hcover : ∀ i, ∃ a x, m a x = i)
    (hglue : ∀ a, Continuous fun p : X a × X a => bordisms.tracePairing (m a p.1) (m a p.2)) :
    SeparableSpace (bordisms.HSHom partitionFunction A B) := by
  apply (bordisms.homKernel partitionFunction A B).separableSpace_of_countable_families m hcover
  intro a
  simp only [bordisms.homKernel_value]
  exact partitionFunction.continuous_ζ.comp (hglue a)

end Wormholes
