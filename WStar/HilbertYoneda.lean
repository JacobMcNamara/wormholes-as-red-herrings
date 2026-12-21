module

public import WStar.BoundedTransformation
public import WStar.HilbertPairing

/-!
# Bounded transformations and unitary isomorphisms for Hilbert pairings

A fully faithful pairing identifies unitary isomorphisms with natural
isomorphisms unitary at every test object. Cauchy completeness of the
source already forces boundedness of every natural transformation.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert.Pairing

universe v w

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  (P : Pairing.{v} C) {Y Z : C}

theorem component_bound (h : IsCauchyComplete.{w} C) (τ : P.against Y ⟶ P.against Z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X, ‖P.component τ X‖ ≤ M := by
  obtain ⟨M,hM⟩ := h.bounded_contravariant τ
  exact ⟨M, (norm_nonneg _).trans (hM (Opposite.op Y)), fun X => hM (Opposite.op X)⟩

theorem transform_unitary {e : Y ≅ Z} (he : e.inv = dagger e.hom) (X : C) :
    IsUnitary ((P.test X).map e.hom) :=
  (P.test X).map_isUnitary (e.isUnitary_hom_iff.mpr he.symm)

def testUnitary {e : Y ≅ Z} (he : e.inv = dagger e.hom) (X : C) :
    P.obj X Y ≃ₗᵢ[ℂ] P.obj X Z :=
  HilbertCat.unitaryEquivLinearIsometryEquiv ⟨_, P.transform_unitary he X⟩

/-- Full faithfulness recovers the space of unitaries as well. -/
def unitaryIsoEquiv (h : P.yoneda.FullyFaithful) (Y Z : C) :
    { e : Y ≅ Z // e.inv = dagger e.hom } ≃
      { e : P.against Y ≅ P.against Z // ∀ X, IsUnitary (e.hom.app X) } := by
  refine Equiv.subtypeEquiv h.isoEquiv (fun e => ?_)
  rw [← Iso.inv_eq_dagger_iff]
  change e.inv = dagger e.hom ↔ P.transform e.inv = (P.transform e.hom).dagger
  rw [← P.transform_dagger]
  exact ⟨fun he => congrArg (fun f : Z ⟶ Y => P.transform f) he,
    fun he => h.map_injective he⟩

end WStar.Hilbert.Pairing
