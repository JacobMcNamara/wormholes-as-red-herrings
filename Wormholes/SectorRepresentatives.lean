module

public import Wormholes.SectorUnitary

/-!
# Choosing representatives for the sum over μ (§7.4)

A μ-sector is a simple object of 𝒞_BU (Definition 7.5). It can be
presented by different minimal projectors, even on different manifolds.
For the index μ in (7.54)–(7.58) choose one such image per unitary
isomorphism class. A nonzero morphism between two such images can
be normalized to a unitary isomorphism, so different representatives
have no nonzero morphisms between them. The index type can be as
large as the type of all these images.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

universe u v w r

variable {Closed : Type u} {Obj : Type v}
  [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u, v, w} Closed Obj} {bordisms : TracePairingData.{u, v, w, r} reflection}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- The representatives `rep i`, their minimality, the vanishing of Hom(μ,ν)
for μ ≄ ν by Schur’s lemma (7.53), and exhaustiveness among images of minimal projectors.
`CBU.sector_classification` proves exhaustiveness in 𝒞_BU. -/
structure SectorRepresentatives (bordisms : TracePairingData.{u, v, w, r} reflection)
    (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) where
  Index : Type (max v r)
  rep : Index → ProjectorImage bordisms partitionFunction traceFolds
  minimal : ∀ i, (rep i).IsMinimal
  separate : ∀ i j, i ≠ j → ∀ f : rep i ⟶ rep j, f = 0
  covers : ∀ (X : ProjectorImage bordisms partitionFunction traceFolds), X.IsMinimal →
    ∃ i, ∃ e : rep i ≅ X, e.inv = imageDagger partitionFunction traceFolds e.hom

/-- Two images of minimal projectors represent the same simple object
up to unitary isomorphism precisely when they are related here. -/
def sectorUnitarySetoid : Setoid {X : ProjectorImage bordisms partitionFunction traceFolds // X.IsMinimal} where
  r X Y := ∃ e : X.val ≅ Y.val, e.inv = imageDagger partitionFunction traceFolds e.hom
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro X
      exact ⟨Iso.refl X.val, (imageDagger_id partitionFunction traceFolds X.val).symm⟩
    · intro X Y h
      obtain ⟨e, he⟩ := h
      refine ⟨e.symm, ?_⟩
      change e.hom = imageDagger partitionFunction traceFolds e.inv
      rw [he, imageDagger_invol]
    · intro X Y W hXY hYW
      obtain ⟨e, he⟩ := hXY
      obtain ⟨f, hf⟩ := hYW
      refine ⟨e ≪≫ f, ?_⟩
      simp only [Iso.trans_inv, Iso.trans_hom, he, hf, imageDagger_comp]

/-- Choose one representative from each class. Existence follows from
Schur’s lemma and the normalization of a nonzero morphism. -/
def sectorRepresentatives (cylinders : bordisms.CylinderSemigroup) : SectorRepresentatives bordisms
    partitionFunction traceFolds where
  Index := Quotient (sectorUnitarySetoid partitionFunction traceFolds)
  rep i := i.out.val
  minimal i := i.out.property
  separate i j hij f := by
    by_contra hf
    obtain ⟨e, he⟩ := ProjectorImage.unitary_iso_of_nonzero cylinders
      i.out.property j.out.property hf
    apply hij
    exact Quotient.out_equiv_out.mp ⟨e, he⟩
  covers X hX := by
    refine ⟨Quotient.mk (sectorUnitarySetoid partitionFunction traceFolds) ⟨X, hX⟩, ?_⟩
    exact Quotient.mk_out (s := sectorUnitarySetoid partitionFunction traceFolds) ⟨X, hX⟩

end Wormholes.TracePairingData
