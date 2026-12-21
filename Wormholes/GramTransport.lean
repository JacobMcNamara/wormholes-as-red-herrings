module

public import Wormholes.GramMatch

/-!
# Unitary transport of Gram-matched arrow families

Unitary changes of source and target projection objects preserve the inner
products of their regular representatives. Independent rectangular matrix
isometries preserve the corresponding Hilbert--Schmidt pairings. Thus a
Gram comparison survives simultaneous transport, including rebracketing.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y X' Y' : ProjectorImage bordisms partitionFunction traceFolds}

namespace ProjectorImage.HSProjector

/-- Postcomposition with a unitary preserves the inner products of regular
representatives of supported arrows. -/
theorem outKet_inner_post (x : X.HSProjector) (d : Y ≅ Y')
    (hd : d.inv = imageDagger partitionFunction traceFolds d.hom) (f g : X ⟶ Y) :
    inner ℂ (x.outKet (f ≫ d.hom)) (x.outKet (g ≫ d.hom)) =
      inner ℂ (x.outKet f) (x.outKet g) := by
  have hdag : (d.hom.val X.obj).adjoint = d.inv.val X.obj := by
    rw [hd]
    rfl
  change inner ℂ (d.hom.val X.obj (x.outKet f)) (d.hom.val X.obj (x.outKet g)) = _
  rw [← ContinuousLinearMap.adjoint_inner_right, hdag]
  change inner ℂ (x.outKet f) (x.outKet ((g ≫ d.hom) ≫ d.inv)) = _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Precomposition with the inverse of a unitary also preserves these
inner products, by taking daggers and using postcomposition. -/
theorem outKet_inner_pre (x : X.HSProjector) (cylinders : bordisms.CylinderSemigroup)
    (x' : X'.HSProjector) (y : Y.HSProjector) (e : X ≅ X')
    (he : e.inv = imageDagger partitionFunction traceFolds e.hom) (f g : X ⟶ Y) :
    inner ℂ (x'.outKet (e.inv ≫ f)) (x'.outKet (e.inv ≫ g)) =
      inner ℂ (x.outKet f) (x.outKet g) := by
  have h := y.outKet_inner_post e he (imageDagger partitionFunction traceFolds f)
    (imageDagger partitionFunction traceFolds g)
  have he' : e.hom = imageDagger partitionFunction traceFolds e.inv := by
    rw [he, imageDagger_invol]
  rw [he', ← imageDagger_comp, ← imageDagger_comp,
    x'.outKet_dagger cylinders y, x'.outKet_dagger cylinders y,
    x.outKet_dagger cylinders y, x.outKet_dagger cylinders y, bordisms.dagger_inner, bordisms.dagger_inner] at h
  exact star_injective h

/-- Simultaneous unitary changes of source and target preserve the intrinsic
Gram pairing, without choosing finite decompositions into simple summands. -/
theorem outKet_inner_transport (x : X.HSProjector) (cylinders : bordisms.CylinderSemigroup)
    (x' : X'.HSProjector) (y : Y.HSProjector) (e : X ≅ X') (d : Y ≅ Y')
    (he : e.inv = imageDagger partitionFunction traceFolds e.hom)
    (hd : d.inv = imageDagger partitionFunction traceFolds d.hom) (f g : X ⟶ Y) :
    inner ℂ (x'.outKet (e.inv ≫ f ≫ d.hom))
        (x'.outKet (e.inv ≫ g ≫ d.hom)) =
      inner ℂ (x.outKet f) (x.outKet g) := by
  rw [← Category.assoc, ← Category.assoc,
    x'.outKet_inner_post d hd, x.outKet_inner_pre cylinders x' y e he]

end ProjectorImage.HSProjector

namespace GramMatch

variable {I J I' J' : Type*} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']

/-- Rectangular isometries on either side preserve the Hilbert--Schmidt
pairing; surjectivity of the coordinate changes is unnecessary. -/
theorem matrix_transport_pairing (U : Matrix I' I ℂ) (V : Matrix J' J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (M N : Matrix J I ℂ) :
    ((V * M * Uᴴ)ᴴ * (V * N * Uᴴ)).trace = (Mᴴ * N).trace := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  rw [← Matrix.mul_assoc Mᴴ N, ← Matrix.mul_assoc U (Mᴴ * N),
    Matrix.trace_mul_cycle, hU, Matrix.one_mul]

variable {x : X.HSProjector} {s : Set (MatrixMorphismPair X Y I J)}

/-- Transport a Gram-matched set along arbitrary unitary isomorphisms of
its endpoints and independent rectangular matrix isometries. -/
theorem transport (h : GramMatch x s) (cylinders : bordisms.CylinderSemigroup)
    (x' : X'.HSProjector) (y : Y.HSProjector) (e : X ≅ X') (d : Y ≅ Y')
    (he : e.inv = imageDagger partitionFunction traceFolds e.hom)
    (hd : d.inv = imageDagger partitionFunction traceFolds d.hom)
    (U : Matrix I' I ℂ) (V : Matrix J' J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    GramMatch x' (Y := Y') (I := I') (J := J')
      ((fun p : MatrixMorphismPair X Y I J =>
        (V * p.1 * Uᴴ, e.inv ≫ p.2 ≫ d.hom)) '' s) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  change ((V * p.1 * Uᴴ)ᴴ * (V * q.1 * Uᴴ)).trace =
    inner ℂ (x'.outKet (e.inv ≫ p.2 ≫ d.hom))
      (x'.outKet (e.inv ≫ q.2 ≫ d.hom))
  rw [matrix_transport_pairing U V hU hV,
    x.outKet_inner_transport cylinders x' y e d he hd]
  exact h p hp q hq

/-- A transported family has matching Gram pairings exactly when the
original family does. -/
theorem transport_iff (cylinders : bordisms.CylinderSemigroup)
    (x' : X'.HSProjector) (y : Y.HSProjector) (e : X ≅ X') (d : Y ≅ Y')
    (he : e.inv = imageDagger partitionFunction traceFolds e.hom)
    (hd : d.inv = imageDagger partitionFunction traceFolds d.hom)
    (U : Matrix I' I ℂ) (V : Matrix J' J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    GramMatch x' (Y := Y') (I := I') (J := J')
      ((fun p : MatrixMorphismPair X Y I J =>
        (V * p.1 * Uᴴ, e.inv ≫ p.2 ≫ d.hom)) '' s) ↔ GramMatch x s := by
  constructor
  · intro h p hp q hq
    have hpair := h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    change ((V * p.1 * Uᴴ)ᴴ * (V * q.1 * Uᴴ)).trace =
      inner ℂ (x'.outKet (e.inv ≫ p.2 ≫ d.hom))
        (x'.outKet (e.inv ≫ q.2 ≫ d.hom)) at hpair
    rw [matrix_transport_pairing U V hU hV,
      x.outKet_inner_transport cylinders x' y e d he hd] at hpair
    exact hpair
  · intro h
    exact h.transport cylinders x' y e d he hd U V hU hV

end GramMatch
end Wormholes.TracePairingData
