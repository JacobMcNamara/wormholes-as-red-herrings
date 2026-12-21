module

import WStar

/-!
# Independent uses of WStar

A rectangular intertwiner space has a predual even when its two fixed
operators are neither normal nor self-adjoint. The second example splits
a projection in the dagger Karoubi envelope, with no linearity hypotheses.
The third recovers adjoints from their matrix entries.
-/

noncomputable section

open WStar WStar.OperatorPredual CategoryTheory TauCeti

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private def intertwiners (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    Submodule ℂ (OperatorFamily (fun _ : Unit => H) (fun _ => K)) where
  carrier := {T | ∀ x, T () (A x) = B (T () x)}
  zero_mem' := by simp
  add_mem' := by
    intro T U hT hU x
    simp only [lp.coeFn_add, Pi.add_apply, add_apply, hT x, hU x, map_add]
  smul_mem' := by
    intro c T hT x
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_apply, hT x, map_smul]

example [CompleteSpace K] (A : H →L[ℂ] H) (B : K →L[ℂ] K) :
    intertwiners A B ≃ₗᵢ[ℂ] StrongDual ℂ (space (intertwiners A B)) :=
  dualEquiv _ fun φ => reconstruct_intertwines (intertwiners A B) φ (a := ()) (b := ())
    A B (fun T => T.property)

example {C : Type*} [Category* C] [DaggerCategory C] {X : Projection C}
    (p : X ⟶ X) (hp : p ≫ p = p) (hs : dagger p = p) :
    ∃ (Y : Projection C) (i : Y ⟶ X), i ≫ dagger i = 𝟙 Y ∧ dagger i ≫ i = p :=
  Projection.splits p hp hs

-- Adjoint entries suffice to identify the dagger, even for infinite index sets.
example {C : Type*} [Category* C] [Preadditive C] [DaggerCategory C]
    {ι κ : Type*} {X : ι → C} {Y : κ → C} {S T : C}
    {u : ∀ i, X i ⟶ S} {v : ∀ j, Y j ⟶ T}
    (hu : IsOrthogonalSum u) (hv : IsOrthogonalSum v) (f : S ⟶ T) (g : T ⟶ S)
    (h : ∀ i j, v j ≫ g ≫ dagger (u i) = dagger (u i ≫ f ≫ dagger (v j))) :
    g = dagger f :=
  hv.entry_ext hu fun j i =>
    (h i j).trans (IsOrthogonalSum.entry_dagger u v f i j).symm
