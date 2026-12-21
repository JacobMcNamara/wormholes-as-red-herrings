module

public import WStar.HilbertPairing

/-!
# Operators and unitary comparisons of Hilbert presheaves

Work in the linear opposite, using ordinary source arrows and
precomposition. Preservation of the dagger gives the exact Gram formula
for vectors obtained from different test objects.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert

universe v
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  (F : Cᵒᵖ ⥤ HilbertCat.{0,v} ℂ) {X Y Z : C}

/-- The operator on Hilbert spaces assigned to an ordinary arrow. -/
def pull (f : X ⟶ Y) : F.obj (Opposite.op Y) →L[ℂ] F.obj (Opposite.op X) :=
  F.map f.op

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] in
theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull F (f ≫ g) = (pull F f).comp (pull F g) :=
  F.map_comp g.op f.op

omit [Preadditive C] [Linear ℂ C] in
theorem pull_gram [F.PreservesDagger] (f : X ⟶ Y) (g : X ⟶ Z)
    (y : F.obj (Opposite.op Y)) (z : F.obj (Opposite.op Z)) :
    inner ℂ (pull F f y) (pull F g z) = inner ℂ y (pull F (dagger f ≫ g) z) := by
  have ha : pull F (dagger f) = (pull F f).adjoint := F.map_dagger f.op
  rw [← ContinuousLinearMap.adjoint_inner_right, pull_comp, ContinuousLinearMap.comp_apply, ha]

omit [DaggerCategory C] in
theorem pull_smul_id [F.Additive] [F.Linear ℂ] (c : ℂ) (x : F.obj (Opposite.op X)) :
    pull F (c • 𝟙 X) x = c • x := by
  have h : pull F (c • 𝟙 X) = c • ContinuousLinearMap.id ℂ _ := by
    unfold pull
    rw [Linear.op_smul, F.map_smul, op_id, F.map_id]
    rfl
  rw [h, smul_apply, ContinuousLinearMap.id_apply]

omit [Linear ℂ C] [DaggerCategory C] in
theorem pull_zero [F.Additive] (y : F.obj (Opposite.op Y)) :
    pull F (0 : X ⟶ Y) y = 0 := by
  have h : pull F (0 : X ⟶ Y) = 0 := F.map_zero _ _
  rw [h]
  rfl

namespace Pairing

variable (P : Pairing.{v} C) (Y : C)
  (e : ∀ X, P.obj X Y ≃ₗᵢ[ℂ] F.obj (Opposite.op X))
  (n : ∀ {X X'} (f : X ⟶ X') x, e X (P.pre Y f x) = pull F f (e X' x))

def comparison : P.against Y ⟶ F where
  app X := ((e X.unop) : P.obj X.unop Y →L[ℂ] F.obj X)
  naturality _ _ f := ContinuousLinearMap.ext (n f.unop)

theorem comparison_unitary (X : Cᵒᵖ) : IsUnitary ((comparison F P Y e n).app X) :=
  HilbertCat.isUnitary_linearIsometryEquiv (X := P.obj X.unop Y) (Y := F.obj X) (e X.unop)

include e n in
theorem exists_unitary [F.PreservesDagger] :
    ∃ u : P.against Y ≅ F, u.inv = u.hom.dagger := by
  let a := comparison F P Y e n
  have h := comparison_unitary F P Y e n
  exact ⟨a.unitaryIso h, by rw [NatTrans.unitaryIso_inv, NatTrans.unitaryIso_hom]⟩

end Pairing
end WStar.Hilbert
