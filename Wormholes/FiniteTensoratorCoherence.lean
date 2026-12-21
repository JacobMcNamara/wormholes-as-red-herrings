module

public import Wormholes.FiniteGrading

/-!
# Solutions from eventual finite-support coherence

Each polynomial generator has a finite bound beyond which its kernel
calculation is available. Taking the union of those bounds for a finite
set of generators produces moments annihilating that set. Coherence
bounds retain the support of the original equation, including terms
that may cancel in its polynomial residual.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical Kronecker

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

open MorphismDiagrams ComplexCoordinates

attribute [local irreducible] MorphismDiagrams.eval

private theorem eventual_commute_pairing {s : Finset (sectors.Index × sectors.Index)}
    (insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s))
      (unitorLaws : boundaryOps.UnitorLaws)
    (hb : insertions.TensoratorIdentities unitorLaws) (hf : insertions.ForwardCommutes unitorLaws)
    (entryIndex₁ entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors × Bool) :
    ∀ p q, insertions.form (insertions.op unitorLaws entryIndex₁ (insertions.op unitorLaws entryIndex₂ p)) q =
      insertions.form (insertions.op unitorLaws entryIndex₂ (insertions.op unitorLaws entryIndex₁ p)) q := by
  have hm := insertions.commute_backward unitorLaws hb.columns hb.rows hf
  by_cases he : entryIndex₁.1.sectorPair ∈ s
  · by_cases hf' : entryIndex₂.1.sectorPair ∈ s
    · exact (FormRadical.commute_iff insertions.form insertions.form_symm insertions.state_positive _ _).mpr
        (insertions.commute_norm unitorLaws hf hm entryIndex₁ entryIndex₂ he hf')
    · have h0 : insertions.op unitorLaws entryIndex₂ = 0 := by rw [SectorInsertions.op, dite_eq_right hf']
      simp [h0]
  · have h0 : insertions.op unitorLaws entryIndex₁ = 0 := by rw [SectorInsertions.op, dite_eq_right he]
    simp [h0]

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)

private theorem generator_eventual_test
    (he : ∀ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, ∃ d :
      Finset (sectors.Index × sectors.Index),
      ∀ {s : Finset (sectors.Index × sectors.Index)}, d ⊆ s →
        ∀ insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s),
          insertions.GradedBasis twistLaws →
          ∀ p r, insertions.kernelCoherence unitorLaws q.val p r)
    (p : ComplexCoordinates.Poly (symmetricLaws.TensoratorEntryIndex sectors))
      (hp : p ∈ symmetricLaws.generators sectors unitorLaws twistLaws) :
    ∃ d : Finset (sectors.Index × sectors.Index),
      ∀ {s : Finset (sectors.Index × sectors.Index)}, d ⊆ s →
        ∀ insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s),
          insertions.GradedBasis twistLaws →
          insertions.TensoratorIdentities unitorLaws → insertions.ForwardCommutes unitorLaws →
            PolynomialTest (insertions.op unitorLaws) insertions.start (LinearMap.ker insertions.form) p 0 := by
  have hr (r : Expr (symmetricLaws.TensoratorEntryIndex sectors)) (hr : r ∈ symmetricLaws.residuals sectors
    unitorLaws twistLaws) :
      ∃ d : Finset (sectors.Index × sectors.Index),
        ∀ {s : Finset (sectors.Index × sectors.Index)}, d ⊆ s →
          ∀ insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s),
            insertions.GradedBasis twistLaws →
            insertions.TensoratorIdentities unitorLaws → insertions.ForwardCommutes unitorLaws →
              Tests (insertions.op unitorLaws) insertions.start (LinearMap.ker insertions.form) r (0, 0) := by
    rcases hr with ⟨b, c, d, rfl⟩ | ⟨q, rfl⟩
    · refine ⟨{b}, ?_⟩
      intro s hs insertions _ hb hf
      have hbs : b ∈ s := hs (Finset.mem_singleton_self b)
      have hm := insertions.commute_backward unitorLaws hb.columns hb.rows hf
      exact (symmetricLaws.gramVec_test sectors _ _ _ b c d).vanish
        ((insertions.bothIn_iff _).mpr (insertions.squared_gram unitorLaws b hbs c d hm (hb.columns b hbs c d)))
    · obtain ⟨d, hd⟩ := he q
      refine ⟨d ∪ q.val.sectorPairs, ?_⟩
      intro s hs insertions ha _ hf
      have hds : d ⊆ s := Finset.subset_union_left.trans hs
      have hqs : q.val.sectorPairs ⊆ s := Finset.subset_union_right.trans hs
      exact (symmetricLaws.coherenceVec_test sectors _ _ _ q.val).vanish
        ((insertions.bothIn_iff _).mpr (insertions.squared_coherence unitorLaws q.val hqs hf
          (hd hds insertions ha)))
  rcases hp with ⟨r, hres, rfl⟩ | ⟨r, hres, rfl⟩
  · obtain ⟨d, hd⟩ := hr r hres
    exact ⟨d, fun hs insertions ha hb hf => (hd hs insertions ha hb hf).1⟩
  · obtain ⟨d, hd⟩ := hr r hres
    exact ⟨d, fun hs insertions ha hb hf => (hd hs insertions ha hb hf).2⟩

private theorem finite_eventual_test
    (he : ∀ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, ∃ d :
      Finset (sectors.Index × sectors.Index),
      ∀ {s : Finset (sectors.Index × sectors.Index)}, d ⊆ s →
        ∀ insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s),
          insertions.GradedBasis twistLaws →
          ∀ p r, insertions.kernelCoherence unitorLaws q.val p r)
    (f : Finset (ComplexCoordinates.Poly (symmetricLaws.TensoratorEntryIndex sectors))) (hf :
      (↑f : Set _) ⊆ symmetricLaws.generators sectors unitorLaws twistLaws) :
    ∃ d : Finset (sectors.Index × sectors.Index),
      ∀ {s : Finset (sectors.Index × sectors.Index)}, d ⊆ s →
        ∀ insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s),
          insertions.GradedBasis twistLaws →
          insertions.TensoratorIdentities unitorLaws → insertions.ForwardCommutes unitorLaws →
            ∀ p ∈ f, PolynomialTest (insertions.op unitorLaws) insertions.start (LinearMap.ker insertions.form)
              p 0 := by
  revert hf
  induction f using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨∅, ?_⟩
    intro s hs insertions ha hb hcomm p hp
    exact False.elim (Finset.notMem_empty p hp)
  | @insert p f hp ih =>
    intro hf
    obtain ⟨d, hd⟩ := ih (fun q hq => hf (Finset.mem_insert_of_mem hq))
    obtain ⟨d', hd'⟩ := generator_eventual_test symmetricLaws sectors unitorLaws twistLaws he p
      (hf (Finset.mem_insert_self p f))
    refine ⟨d ∪ d', ?_⟩
    intro s hs insertions ha hb hcomm q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hd' (Finset.subset_union_right.trans hs) insertions ha hb hcomm
    · exact hd (Finset.subset_union_left.trans hs) insertions ha hb hcomm q hq

/-- Eventual kernel coherence on every individual equation suffices for a global solution. -/
theorem coherentTensorators_of_eventual (tri : boundaryOps.Triangles)
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) =
      boundaryOps.ident (disjointUnion.obj A B))
    (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C)
    (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
      (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hc : ∀ {s : Finset (sectors.Index × sectors.Index)}
      (insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s)),
        insertions.GradedBasis twistLaws → insertions.ForwardCommutes unitorLaws)
    (he : ∀ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, ∃ d :
      Finset (sectors.Index × sectors.Index),
      ∀ {s : Finset (sectors.Index × sectors.Index)}, d ⊆ s →
        ∀ insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s),
          insertions.GradedBasis twistLaws →
          ∀ p r, insertions.kernelCoherence unitorLaws q.val p r) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty := by
  apply (symmetricLaws.coherentTensorators_iff_no_certificate sectors unitorLaws twistLaws).mpr
  apply no_certificate_of_moments (symmetricLaws.generators sectors unitorLaws twistLaws)
  intro f hf test
  obtain ⟨d, hd⟩ := finite_eventual_test symmetricLaws sectors unitorLaws twistLaws he f hf
  obtain ⟨insertions, ha, hb, _⟩ := symmetricLaws.block_graded sectors unitorLaws twistLaws tri hi hs hp hh d
  have hcomm := hc insertions ha
  have hz : ∀ q ∈ (↑f : Set _),
      PolynomialTest (insertions.op unitorLaws) insertions.start (LinearMap.ker insertions.form) q 0 :=
    hd (Finset.Subset.refl _) insertions ha hb hcomm
  obtain ⟨M, h1, hpos, hvan⟩ :=
    moments_of_operators insertions.form (insertions.op unitorLaws) insertions.start (LinearMap.ker
      insertions.form) (↑f : Set _)
      insertions.form_symm insertions.state_positive insertions.identityIndex_normalized le_rfl
        (insertions.op_symmetric unitorLaws)
      (eventual_commute_pairing symmetricLaws sectors insertions unitorLaws hb hcomm) hz
  exact ⟨M, h1, fun p _ => hpos p, fun p _ q hq => hvan p q hq⟩

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
