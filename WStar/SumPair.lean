module

public import WStar.FullEmbedding
public import WStar.NormalSum
public import WStar.MatrixProduct

/-!
# Transport of entries between orthogonal sums

Let `I` be a fully faithful linear dagger functor and `F` a linear
dagger functor on its domain. Sums of the same labels under `I` and
`F` give a matrix problem for extending `F` along `I`.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [DaggerCategory C] [DaggerCategory D]

/-- Orthogonal sums with common labels. Neither category needs
a preferred choice of sum object. -/
structure SumPair (I : A ⥤ C) (F : A ⥤ D) where
  Index : Type w
  label : Index → A
  src : C
  tgt : D
  sourceInclusion : ∀ i, I.obj (label i) ⟶ src
  targetInclusion : ∀ i, F.obj (label i) ⟶ tgt
  hu : IsOrthogonalSum sourceInclusion
  hv : IsOrthogonalSum targetInclusion

namespace SumPair

open IsOrthogonalSum

variable [Preadditive A] [Linear ℂ A] [Linear ℂ C] [Linear ℂ D]
  (I : A ⥤ C) [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ]
  (F : A ⥤ D) [F.Additive] [F.Linear ℂ] {X Y Z : A}

/-- The linear action on hom spaces between original objects. -/
def onHom (X Y : A) : (I.obj X ⟶ I.obj Y) →ₗ[ℂ] (F.obj X ⟶ F.obj Y) :=
  F.mapLinearMap ℂ ∘ₗ preimageLinear I X Y

omit [DaggerCategory C] [DaggerCategory D] in
@[simp] theorem onHom_map (f : X ⟶ Y) : onHom I F X Y (I.map f) = F.map f := by
  change F.map (I.preimage (I.map f)) = _
  rw [I.preimage_map]

omit [DaggerCategory C] [DaggerCategory D] in
theorem onHom_comp (f : I.obj X ⟶ I.obj Y) (g : I.obj Y ⟶ I.obj Z) :
    onHom I F X Z (f ≫ g) = onHom I F X Y f ≫ onHom I F Y Z g := by
  obtain ⟨a, rfl⟩ := I.map_surjective f
  obtain ⟨b, rfl⟩ := I.map_surjective g
  rw [← I.map_comp, onHom_map, onHom_map, onHom_map, F.map_comp]

variable [DaggerCategory A] [I.PreservesDagger] [F.PreservesDagger]

theorem onHom_dagger (f : I.obj X ⟶ I.obj Y) :
    onHom I F Y X (dagger f) = dagger (onHom I F X Y f) := by
  change F.map (I.preimage (dagger f)) = dagger (F.map (I.preimage f))
  rw [preimage_dagger, F.map_dagger]

variable {I F} (R S T : SumPair.{w} I F)

/-- Apply the functor to the entries, without assuming the resulting
matrix already defines an arrow. -/
def coeff (f : R.src ⟶ S.src) (i : R.Index) (j : S.Index) :
    F.obj (R.label i) ⟶ F.obj (S.label j) :=
  onHom I F _ _ (entry R.sourceInclusion S.sourceInclusion f i j)

theorem coeff_dagger (f : R.src ⟶ S.src) (i : R.Index) (j : S.Index) :
    S.coeff R (dagger f) j i = dagger (R.coeff S f i j) := by
  rw [coeff, coeff, entry_dagger, onHom_dagger]

omit [DaggerCategory A] [I.PreservesDagger] [F.PreservesDagger] in
theorem coeff_partial_comp (f : R.src ⟶ S.src) (g : S.src ⟶ T.src)
    (s : Finset S.Index) (i : R.Index) (k : T.Index) :
    R.coeff T (f ≫ partialRange S.sourceInclusion s ≫ g) i k =
      ∑ j ∈ s, R.coeff S f i j ≫ S.coeff T g j k := by
  simp only [coeff, entry_partial_comp, map_sum, onHom_comp]

variable [DaggerPreadditive D]

theorem finite_comp_dagger (f : R.src ⟶ S.src) (s : Finset R.Index) (t : Finset S.Index) :
    finiteMatrix R.targetInclusion S.targetInclusion (R.coeff S f) s t ≫ dagger (finiteMatrix R.targetInclusion
      S.targetInclusion (R.coeff S f) s t) =
      finiteMatrix R.targetInclusion R.targetInclusion (R.coeff R (f ≫ partialRange S.sourceInclusion t ≫
        dagger f)) s s := by
  rw [dagger_finiteMatrix, S.hv.finiteMatrix_comp]
  congr 1
  funext i j
  simp only [coeff_partial_comp, coeff_dagger]

end SumPair
end WStar
