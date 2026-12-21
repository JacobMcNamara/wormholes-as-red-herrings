module

public import WStar.RestrictedEquivalence
public import WStar.HilbertPresheafNorm

/-!
# The operator norm on restricted Yoneda transformations

A uniform bound on the test objects extends with the same constant.
Consequently a norm-detecting action on the entire completion is also
norm-detecting on the original generators.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert.BoundedPresheaf

universe v
variable {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B] [DaggerCategory B]
  [∀ X Y : B, Norm (X ⟶ Y)] {preduals₁ : Presentation B}
  {F targetPresheaf : BoundedPresheaf.{v} preduals₁} (f : F ⟶ targetPresheaf)

theorem uniform_nonneg : 0 ≤ ‖f‖ :=
  Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ => CStarCategory.norm_nonneg _)

theorem norm_evaluate_le (X : B) : ‖(evaluate preduals₁ X).map f‖ ≤ ‖f‖ := by
  obtain ⟨M,_,h⟩ := f.property
  exact le_csSup (s := Set.range fun Y => ‖(evaluate preduals₁ Y).map f‖)
    ⟨M,Set.forall_mem_range.mpr (fun Y => h (Opposite.op Y))⟩ ⟨X,rfl⟩

end WStar.Hilbert.BoundedPresheaf

open CategoryTheory CategoryTheory.Functor TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert.Representation

universe v

variable {B C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Category* B] [Preadditive B] [Linear ℂ B] [DaggerCategory B]
  [DaggerPreadditive B] [DaggerLinear ℂ B] [∀ X Y : B, Norm (X ⟶ Y)] [CStarCategory B]
  {preduals₂ : Presentation C} {P : Pairing.{v} C} (A : Representation preduals₂ P)
  {I : B ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {preduals₁ : Presentation B} (n : preduals₁.Normal preduals₂ I) (g : Generates.{v} I)

variable (d : P.DetectsNorm)
  {F targetPresheaf : BoundedPresheaf.{v} preduals₁}

local notation "L" => A.restrictedEquivalence n g

open BoundedPresheaf

include d in
theorem restricted_norm_forward {X Y : C} (f : X ⟶ Y) :
    ‖(L).functor.map f‖ = ‖f‖ := by
  let t := (L).functor.map f
  apply le_antisymm
  · exact Real.sSup_le (Set.forall_mem_range.mpr fun a =>
      (P.test (I.obj a)).norm_map_le f) (CStarCategory.norm_nonneg f)
  have h (a : Bᵒᵖ) : ‖(whiskerLeft I.op (P.transform f)).app a‖ ≤ ‖t‖ :=
    norm_evaluate_le t a.unop
  obtain ⟨τ,⟨ht,he⟩,_⟩ := g.op.extend_bounded (A.against_normal X) (A.against_normal Y)
    (whiskerLeft I.op (P.transform f)) (uniform_nonneg t) h
  have e : τ = P.transform f := g.op.nat_ext (A.against_normal X) he
  rw [e] at ht
  exact (d f).2 (Set.forall_mem_range.mpr fun a => ht (Opposite.op a))

theorem restricted_inverse_point (f : F ⟶ targetPresheaf) (X : B) :
    ‖(evaluate preduals₁ X).map ((L).functor.map ((L).inverse.map f))‖ =
      ‖(evaluate preduals₁ X).map f‖ := by
  let E := evaluate.{v} preduals₁ X
  have hu (H : BoundedPresheaf.{v} preduals₁) : IsUnitary (E.map (A.restrictedCompare n g H).hom) :=
    E.map_isUnitary ((A.restrictedCompare n g H).isUnitary_hom_iff.mpr
      (A.restrictedCompare_unitary n g H).symm)
  rw [A.restricted_inverse_map]
  change ‖E.map ((A.restrictedCompare n g F).hom ≫ f ≫
    (A.restrictedCompare n g targetPresheaf).inv)‖ = ‖E.map f‖
  rw [E.map_comp, E.map_comp, norm_unitary_comp (hu F), A.restrictedCompare_unitary,
    E.map_dagger, norm_comp_unitary _ (hu targetPresheaf).dagger]

include d in
theorem restricted_norm_inverse (f : F ⟶ targetPresheaf) :
    ‖(L).inverse.map f‖ = ‖f‖ := by
  rw [← A.restricted_norm_forward n g d]
  exact congrArg sSup (congrArg Set.range (funext (A.restricted_inverse_point n g f)))

include A n g d in
theorem restricted_cStar : CStarCategory (BoundedPresheaf.{v} preduals₁) :=
  cStarCategory_of_embedding (L).inverse (A.restricted_norm_inverse n g d)

end WStar.Hilbert.Representation
