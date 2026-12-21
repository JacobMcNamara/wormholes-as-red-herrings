module

public import WStar.HilbertRepresentation
public import WStar.CStarTensor
public import WStar.FullEmbedding

/-!
# The uniform norm of a Hilbert presheaf transformation

A norm-detecting Yoneda pairing identifies the operator supremum with
the norm of the representing arrow. This proves boundedness of all
transformations in the target and supplies the C*-category laws for
that same norm.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert

universe v

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [∀ X Y : C, Norm (X ⟶ Y)] {preduals : Presentation C}

namespace Presheaf

instance : DaggerPreadditive (Presheaf.{v} preduals) where
  dagger_add f g := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    change (f.hom + g.hom).dagger.app X =
      (f.hom.dagger + g.hom.dagger).app X
    rw [NatTrans.dagger_app, NatTrans.app_add, NatTrans.app_add,
      NatTrans.dagger_app, NatTrans.dagger_app, dagger_add]

instance : DaggerLinear ℂ (Presheaf.{v} preduals) where
  dagger_smul c f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    change (c • f.hom).dagger.app X = (star c • f.hom.dagger).app X
    rw [NatTrans.dagger_app, NatTrans.app_smul, NatTrans.app_smul,
      NatTrans.dagger_app, dagger_smul]

/-- Uniform operator norm. Use this scope where the transformations
have a uniform bound, as proved below for a represented category. -/
scoped instance uniformNorm (F targetPresheaf : Presheaf.{v} preduals) : Norm (F ⟶ targetPresheaf) where
  norm f := sSup (Set.range (fun X : C => ‖(evaluate preduals X).map f‖))

end Presheaf

open scoped Presheaf

/-- The operator norms of all second-variable actions recover the norm. -/
def Pairing.DetectsNorm (P : Pairing.{v} C) : Prop :=
  ∀ {Y Z : C} (f : Y ⟶ Z), IsLUB (Set.range (fun X : C => ‖(P.test X).map f‖)) ‖f‖

namespace Representation

variable {P : Pairing.{v} C} (A : Representation preduals P)
  {F targetPresheaf : Presheaf.{v} preduals} (d : P.DetectsNorm)

theorem inverse_point (f : F ⟶ targetPresheaf) (X : C) :
    ‖(P.test X).map (A.equivalence.inverse.map f)‖ = ‖(Presheaf.evaluate preduals X).map f‖ := by
  let E := Presheaf.evaluate.{v} preduals X
  have hu (H : Presheaf.{v} preduals) : IsUnitary (E.map (A.compare H).hom) :=
    E.map_isUnitary ((A.compare H).isUnitary_hom_iff.mpr (A.compare_unitary H).symm)
  change ‖E.map (A.forward.map (A.equivalence.inverse.map f))‖ = ‖E.map f‖
  rw [A.inverse_map]
  change ‖E.map ((A.compare F).hom ≫ f ≫ (A.compare targetPresheaf).inv)‖ = ‖E.map f‖
  rw [E.map_comp, E.map_comp, norm_unitary_comp (hu F),
    A.compare_unitary, E.map_dagger, norm_comp_unitary _ (hu targetPresheaf).dagger]

include d in
theorem norm_isLUB (f : F ⟶ targetPresheaf) :
    IsLUB (Set.range (fun X : C => ‖(Presheaf.evaluate preduals X).map f‖))
      ‖A.equivalence.inverse.map f‖ := by
  simp_rw [← A.inverse_point f]
  exact d _

include d in
theorem norm_inverse (f : F ⟶ targetPresheaf) : ‖A.equivalence.inverse.map f‖ = ‖f‖ :=
  ((A.norm_isLUB d f).csSup_eq ⟨_,A.obj F,rfl⟩).symm

include A d in
theorem norm_app_le (f : F ⟶ targetPresheaf) (X : C) : ‖(Presheaf.evaluate preduals X).map f‖ ≤ ‖f‖ :=
  ((A.norm_isLUB d f).1 ⟨X,rfl⟩).trans_eq (A.norm_inverse d f)

include A d in
theorem cStar [DaggerPreadditive C] [DaggerLinear ℂ C] [CStarCategory C] :
    CStarCategory (Presheaf.{v} preduals) :=
  cStarCategory_of_embedding A.equivalence.inverse (A.norm_inverse d)

end Representation
end WStar.Hilbert
