module

public import WStar.RestrictedYoneda
public import WStar.NormalFaithful
public import WStar.FullEmbedding

/-!
# Unitary equivalence with presheaves on generators

Restriction represents each normal presheaf. Its comparison is an
isomorphism of bounded presheaves since the components are unitary.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Presentation

variable {B C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Category* B] [Preadditive B] [Linear ℂ B] [DaggerCategory B]
  [DaggerPreadditive B] [DaggerLinear ℂ B] [∀ X Y : B, Norm (X ⟶ Y)] [CStarCategory B]
  {preduals₁ : Presentation C} {preduals₂ : Presentation B}
  {I : B ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]

/-- A fully faithful normal linear dagger functor has normal preimages. -/
theorem Normal.preimage (n : preduals₂.Normal preduals₁ I) (X Y : B) :
    (preduals₁.hom (I.obj X) (I.obj Y)).Normal (preduals₂.hom X Y) I.preimage := by
  let f := preimageLinear I X Y
  refine (preduals₁.hom _ _).normal_of_injective (preduals₂.hom X Y) (preduals₁.hom _ _) f (M := 1)
    ?_ (I.mapLinearMap ℂ) (n X Y) I.map_injective ?_
  · intro x
    rw [← I.norm_map (f x), one_mul]
    exact le_of_eq (congrArg norm (I.map_preimage x))
  · change (preduals₁.hom _ _).Normal (preduals₁.hom _ _) (fun x => I.map (I.preimage x))
    simp_rw [I.map_preimage]
    exact normal_id preduals₁ _ _

end WStar.Presentation

namespace WStar.Hilbert.Representation

universe v

variable {B C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Category* B] [Preadditive B] [Linear ℂ B] [DaggerCategory B]
  [DaggerPreadditive B] [DaggerLinear ℂ B] [∀ X Y : B, Norm (X ⟶ Y)] [CStarCategory B]
  {preduals₁ : Presentation C} {P : Pairing.{v} C} (A : Representation preduals₁ P)
  {I : B ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {preduals₂ : Presentation B} (n : preduals₂.Normal preduals₁ I) (g : Generates.{v} I)

include A n g in
/-- A Hilbert presheaf on the generators is normal if and only if it has
a unitary representation by a completed object. -/
theorem restricted_normal_iff_representable
    (F : Bᵒᵖ ⥤ HilbertCat.{0,v} ℂ)
    [F.Additive] [F.Linear ℂ] [F.PreservesDagger] :
    preduals₂.opposite.Normal presentation F ↔
      ∃ Y, ∃ e : I.op ⋙ P.against Y ≅ F, e.inv = e.hom.dagger := by
  constructor
  · exact A.representableOn g (preduals₂ := preduals₂) n.preimage F
  · rintro ⟨Y,e,_⟩
    exact ((A.against_normal Y).comp n.op).of_iso e

theorem unitary_le_one {X Y : HilbertCat.{0,v} ℂ} (u : X ⟶ Y)
    (hu : IsUnitary u) : ‖u‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← CStarCategory.norm_self_comp_dagger, hu.hom_dagger_id, one_pow]
  exact CStarCategory.norm_id_le_one _

omit [DaggerPreadditive B] [DaggerLinear ℂ B] [CStarCategory B] in
/-- A unitary comparison lies in the bounded category, in both directions. -/
def boundedIso {F targetPresheaf : BoundedPresheaf.{v} preduals₂}
    (e : F.val.obj ≅ targetPresheaf.val.obj) (he : e.inv = e.hom.dagger) : F ≅ targetPresheaf where
  hom := ⟨e.hom,1,zero_le_one,fun X =>
    unitary_le_one _ (e.inv_eq_dagger_iff.mp he X)⟩
  inv := ⟨e.inv,1,zero_le_one,fun X => by
    rw [he, NatTrans.dagger_app]
    exact unitary_le_one _ (e.inv_eq_dagger_iff.mp he X).dagger⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

include g in
theorem restricted_representable (F : BoundedPresheaf.{v} preduals₂) :
    ∃ Y, ∃ e : (A.restricted n).obj Y ≅ F, e.inv = dagger e.hom := by
  obtain ⟨Y,e,he⟩ := A.representableOn g (preduals₂ := preduals₂) n.preimage F.val.obj (Presheaf.normal F.val)
  exact ⟨Y,boundedIso e he,Subtype.ext he⟩

def restrictedObj (F : BoundedPresheaf.{v} preduals₂) : C :=
  (A.restricted_representable n g F).choose

def restrictedCompare (F : BoundedPresheaf.{v} preduals₂) :
    (A.restricted n).obj (A.restrictedObj n g F) ≅ F :=
  (A.restricted_representable n g F).choose_spec.choose

theorem restrictedCompare_unitary (F : BoundedPresheaf.{v} preduals₂) :
    (A.restrictedCompare n g F).inv = dagger (A.restrictedCompare n g F).hom :=
  (A.restricted_representable n g F).choose_spec.choose_spec

/-- W*-Yoneda equivalence on the original test objects. -/
def restrictedEquivalence : C ≌ BoundedPresheaf.{v} preduals₂ :=
  UnitaryPreimage.equivalence (A.restrictedFull n g) (A.restrictedObj n g)
    (A.restrictedCompare n g)

local notation "L" => A.restrictedEquivalence n g

instance : (L).functor.Additive := inferInstanceAs (A.restricted n).Additive
instance : (L).functor.Linear ℂ := inferInstanceAs ((A.restricted n).Linear ℂ)
instance : (L).functor.PreservesDagger := inferInstanceAs (A.restricted n).PreservesDagger

instance : (L).inverse.PreservesDagger :=
  UnitaryPreimage.inverse_dagger (A.restrictedFull n g) (A.restrictedObj n g)
    (A.restrictedCompare n g) (A.restrictedCompare_unitary n g)

theorem restricted_unit_unitary (X : C) :
    (L).unitIso.inv.app X = dagger ((L).unitIso.hom.app X) :=
  UnitaryPreimage.unit_unitary (A.restrictedFull n g) (A.restrictedObj n g)
    (A.restrictedCompare n g) (A.restrictedCompare_unitary n g) X

theorem restricted_counit_unitary (F : BoundedPresheaf.{v} preduals₂) :
    (L).counitIso.inv.app F = dagger ((L).counitIso.hom.app F) :=
  A.restrictedCompare_unitary n g F

theorem restricted_inverse_map {F targetPresheaf : BoundedPresheaf.{v} preduals₂} (f : F ⟶ targetPresheaf) :
    (L).functor.map ((L).inverse.map f) =
      (A.restrictedCompare n g F).hom ≫ f ≫ (A.restrictedCompare n g targetPresheaf).inv :=
  (A.restrictedFull n g).map_preimage _

end WStar.Hilbert.Representation
