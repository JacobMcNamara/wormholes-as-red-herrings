module

public import WStar.HilbertPresheafCategory

/-!
# A unitary equivalence from a W*-Yoneda representation

A fully faithful pairing representing all normal Hilbert presheaves
gives a dagger equivalence. Its inverse on objects is exactly the given
representing object, and the counit is the chosen unitary comparison.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert

universe v

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [∀ X Y : C, Norm (X ⟶ Y)] (preduals : Presentation C) (P : Pairing.{v} C)

/-- A solution of the Hilbert representability problem, with specified
object representatives and a fully faithful, separately normal pairing. -/
structure Representation where
  against_normal : ∀ Y, preduals.opposite.Normal presentation (P.against Y)
  test_normal : ∀ X, preduals.Normal presentation (P.test X)
  fullyFaithful : P.yoneda.FullyFaithful
  obj : Presheaf.{v} preduals → C
  comparison : ∀ F, P.against (obj F) ≅ F.obj
  unitary : ∀ F, (comparison F).inv = (comparison F).hom.dagger

namespace Representation

variable {preduals P} (A : Representation preduals P)

abbrev forward := P.normalYoneda preduals A.against_normal

def compare (F : Presheaf.{v} preduals) : A.forward.obj (A.obj F) ≅ F :=
  (presheaves preduals).isoMk (A.comparison F)

theorem compare_unitary (F : Presheaf.{v} preduals) : (A.compare F).inv = dagger (A.compare F).hom :=
  ObjectProperty.hom_ext _ (A.unitary F)

abbrev full := P.normalFullyFaithful preduals A.against_normal A.fullyFaithful

/-- The Yoneda equivalence including its chosen unitary inverse. -/
def equivalence : C ≌ Presheaf.{v} preduals :=
  UnitaryPreimage.equivalence A.full A.obj A.compare

instance : A.equivalence.functor.PreservesDagger :=
  inferInstanceAs A.forward.PreservesDagger

instance : A.equivalence.functor.Additive := inferInstanceAs A.forward.Additive

instance : A.equivalence.functor.Linear ℂ := inferInstanceAs (A.forward.Linear ℂ)

instance : A.equivalence.inverse.PreservesDagger :=
  UnitaryPreimage.inverse_dagger A.full A.obj A.compare A.compare_unitary

theorem unit_unitary (X : C) :
    A.equivalence.unitIso.inv.app X = dagger (A.equivalence.unitIso.hom.app X) :=
  UnitaryPreimage.unit_unitary A.full A.obj A.compare A.compare_unitary X

theorem counit_unitary (F : Presheaf.{v} preduals) :
    A.equivalence.counitIso.inv.app F = dagger (A.equivalence.counitIso.hom.app F) :=
  UnitaryPreimage.counit_unitary A.full A.obj A.compare A.compare_unitary F

theorem inverse_map {F targetPresheaf : Presheaf.{v} preduals} (f : F ⟶ targetPresheaf) :
    A.forward.map (A.equivalence.inverse.map f) =
      (A.compare F).hom ≫ f ≫ (A.compare targetPresheaf).inv :=
  A.full.map_preimage _

end Representation
end WStar.Hilbert
