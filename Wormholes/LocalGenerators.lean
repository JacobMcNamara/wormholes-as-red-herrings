module

public import Wormholes.TensorCertificates

/-!
# Solutions from moments on finite sets of tensorator blocks

Every finite set of polynomial generators is supported on finitely many
blocks. Positive normalized moments annihilating the local generators
therefore exclude every finite certificate and yield a global solution.
-/

@[expose] public noncomputable section
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)

/-- Real and imaginary generators of the equations carried by a finite set
of tensorator blocks. -/
def localGenerators (s : Finset (sectors.Index × sectors.Index)) :
    Set (ComplexCoordinates.Poly (symmetricLaws.TensoratorEntryIndex sectors)) :=
  ComplexCoordinates.components
    {p | (∃ b ∈ s, ∃ c d, p = symmetricLaws.gramResidual sectors b c d) ∨
      (∃ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, q.val.sectorPairs ⊆ s ∧ p =
        symmetricLaws.coherenceResidual sectors q.val)}

theorem localGenerators_mono {s s' : Finset (sectors.Index × sectors.Index)} (h : s ⊆ s') :
    symmetricLaws.localGenerators sectors unitorLaws twistLaws s ⊆ symmetricLaws.localGenerators sectors
      unitorLaws twistLaws s' := by
  have hr :
      {p | (∃ b ∈ s, ∃ c d, p = symmetricLaws.gramResidual sectors b c d) ∨
        (∃ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, q.val.sectorPairs ⊆ s ∧ p =
          symmetricLaws.coherenceResidual sectors q.val)} ⊆
      {p | (∃ b ∈ s', ∃ c d, p = symmetricLaws.gramResidual sectors b c d) ∨
        (∃ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, q.val.sectorPairs ⊆ s' ∧ p =
          symmetricLaws.coherenceResidual sectors q.val)} := by
    rintro p (⟨b,hb,c,d,he⟩ | ⟨q,hq,he⟩)
    · exact Or.inl ⟨b,h hb,c,d,he⟩
    · exact Or.inr ⟨q,hq.trans h,he⟩
  exact Set.union_subset_union (Set.image_mono hr) (Set.image_mono hr)

/-- Each global generator belongs to the generators of some finite block set. -/
theorem generator_mem_local (p : ComplexCoordinates.Poly (symmetricLaws.TensoratorEntryIndex sectors))
    (hp : p ∈ symmetricLaws.generators sectors unitorLaws twistLaws) :
    ∃ s : Finset (sectors.Index × sectors.Index), p ∈ symmetricLaws.localGenerators sectors unitorLaws
      twistLaws s := by
  have hr (q : ComplexCoordinates.Expr (symmetricLaws.TensoratorEntryIndex sectors))
    (hq : q ∈ symmetricLaws.residuals sectors unitorLaws twistLaws) :
      ∃ s : Finset (sectors.Index × sectors.Index),
        (∃ b ∈ s, ∃ c d, q = symmetricLaws.gramResidual sectors b c d) ∨
        (∃ a : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, a.val.sectorPairs ⊆ s ∧ q =
          symmetricLaws.coherenceResidual sectors a.val) := by
    rcases hq with ⟨b,c,d,he⟩ | ⟨a,he⟩
    · exact ⟨{b},Or.inl ⟨b,Finset.mem_singleton_self b,c,d,he⟩⟩
    · exact ⟨a.val.sectorPairs,Or.inr ⟨a,Finset.Subset.refl _,he⟩⟩
  rcases hp with ⟨q,hq,he⟩ | ⟨q,hq,he⟩
  · obtain ⟨s,hs⟩ := hr q hq
    exact ⟨s,Or.inl ⟨q,hs,he⟩⟩
  · obtain ⟨s,hs⟩ := hr q hq
    exact ⟨s,Or.inr ⟨q,hs,he⟩⟩

/-- One finite block set contains any prescribed finite family of generators. -/
theorem finite_generators_local (f : Finset (ComplexCoordinates.Poly (symmetricLaws.TensoratorEntryIndex
    sectors)))
    (hf : (↑f : Set _) ⊆ symmetricLaws.generators sectors unitorLaws twistLaws) :
    ∃ s : Finset (sectors.Index × sectors.Index), (↑f : Set _) ⊆ symmetricLaws.localGenerators sectors
      unitorLaws twistLaws s := by
  revert hf
  induction f using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨∅,by simp⟩
  | @insert p f hp ih =>
    intro hf
    obtain ⟨s,hs⟩ := ih (fun q hq => hf (Finset.mem_insert_of_mem hq))
    obtain ⟨s',hs'⟩ := symmetricLaws.generator_mem_local sectors unitorLaws twistLaws p (hf
      (Finset.mem_insert_self p f))
    refine ⟨s ∪ s',?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact symmetricLaws.localGenerators_mono sectors unitorLaws twistLaws Finset.subset_union_right hs'
    · exact symmetricLaws.localGenerators_mono sectors unitorLaws twistLaws Finset.subset_union_left (hs hq)

/-- Positive normalized moments on every finite block set yield a solution
of all Gram and coherence equations. -/
theorem coherentTensorators_of_local_moments
    (h : ∀ s : Finset (sectors.Index × sectors.Index),
      ∃ L : ComplexCoordinates.Poly (symmetricLaws.TensoratorEntryIndex sectors) →ₗ[ℝ] ℝ,
        L 1 = 1 ∧ (∀ p, 0 ≤ L (p*p)) ∧
          ∀ p, ∀ q ∈ symmetricLaws.localGenerators sectors unitorLaws twistLaws s, L (p*q) = 0) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty := by
  apply (symmetricLaws.coherentTensorators_iff_no_certificate sectors unitorLaws twistLaws).mpr
  apply no_certificate_of_moments (symmetricLaws.generators sectors unitorLaws twistLaws)
  intro f hf test
  obtain ⟨s,hs⟩ := symmetricLaws.finite_generators_local sectors unitorLaws twistLaws f hf
  obtain ⟨L,h1,hpos,hvan⟩ := h s
  exact ⟨L,h1,fun p _ => hpos p,fun p _ q hq => hvan p q (hs hq)⟩

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
