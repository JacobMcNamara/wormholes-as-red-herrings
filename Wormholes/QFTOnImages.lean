module

public import Wormholes.ProjectorImage
public import Wormholes.ProjectionRange
public import Wormholes.LiftAlgebra
public import Wormholes.LiftFaithful
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# A Hilbert-space realization of the projection category

Given an evolution with hom-ket data, a projection object acts on the closed
range of its lifted projection. A supported arrow acts by restriction of its
lift. Both support equations allow recovery of the original lifted operator,
so the induced action remains faithful.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes

universe h hb e

/-- Complex Hilbert spaces, with bounded linear maps as morphisms. -/
structure HilbertObject where
  space : Type h
  [normed : NormedAddCommGroup space]
  [innerSpace : InnerProductSpace ℂ space]
  [complete : CompleteSpace space]

attribute [instance] HilbertObject.normed HilbertObject.innerSpace HilbertObject.complete

namespace HilbertObject

instance : Category HilbertObject.{h} where
  Hom X Y := X.space →L[ℂ] Y.space
  id X := ContinuousLinearMap.id ℂ X.space
  comp f g := ContinuousLinearMap.comp g f
  id_comp f := ContinuousLinearMap.comp_id f
  comp_id f := ContinuousLinearMap.id_comp f
  assoc f g k := (ContinuousLinearMap.comp_assoc k g f).symm

instance : Preadditive HilbertObject.{h} where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.space →L[ℂ] Y.space))
  add_comp _ _ _ f g k := ContinuousLinearMap.comp_add k f g
  comp_add _ _ _ f g k := ContinuousLinearMap.add_comp g k f

instance : Linear ℂ HilbertObject.{h} where
  homModule X Y := inferInstanceAs (Module ℂ (X.space →L[ℂ] Y.space))
  smul_comp _ _ _ c f g := ContinuousLinearMap.comp_smul g c f
  comp_smul _ _ _ f c g := ContinuousLinearMap.smul_comp c g f

/-- Dagger on the target category. -/
def dagger {X Y : HilbertObject} (f : X ⟶ Y) : Y ⟶ X :=
  ContinuousLinearMap.adjoint (show X.space →L[ℂ] Y.space from f)

end HilbertObject

namespace TracePairingData.EuclideanEvolution

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders} {traceFolds : bordisms.TraceFolds}
    (K : ∀ A B, evolution.HomKetData.{h,hb,e} A B)
  {X Y W : ProjectorImage bordisms partitionFunction traceFolds}

/-- Ambient bounded operator associated to an arrow of the projection category. -/
def supportedLift (f : X ⟶ Y) : evolution.stateSpace X.obj →L[ℂ] evolution.stateSpace Y.obj :=
  lift K (show InBicommutant partitionFunction traceFolds f.val from f.property.1)

theorem supportedLift_comp (f : X ⟶ Y) (g : Y ⟶ W) :
    supportedLift K (f ≫ g) = (supportedLift K g).comp (supportedLift K f) :=
  lift_comp K (show InBicommutant partitionFunction traceFolds f.val from f.property.1)
    (show InBicommutant partitionFunction traceFolds g.val from g.property.1)

theorem supportedLift_add (f g : X ⟶ Y) :
    supportedLift K (f + g) = supportedLift K f + supportedLift K g :=
  lift_add K (show InBicommutant partitionFunction traceFolds f.val from f.property.1)
    (show InBicommutant partitionFunction traceFolds g.val from g.property.1)

theorem supportedLift_smul (c : ℂ) (f : X ⟶ Y) :
    supportedLift K (c • f) = c • supportedLift K f :=
  lift_smul K c (show InBicommutant partitionFunction traceFolds f.val from f.property.1)

theorem supportedLift_dagger (f : X ⟶ Y) :
    supportedLift K (imageDagger partitionFunction traceFolds f) = (supportedLift K f).adjoint :=
  lift_adjoint K (show InBicommutant partitionFunction traceFolds f.val from f.property.1)

/-- The projection acting on the ambient Hilbert space. -/
def liftProjector (X : ProjectorImage bordisms partitionFunction traceFolds) :
    evolution.stateSpace X.obj →L[ℂ] evolution.stateSpace X.obj :=
  lift K X.isProjector.mem

theorem liftProjector_idem (X : ProjectorImage bordisms partitionFunction traceFolds) :
    (liftProjector K X).comp (liftProjector K X) = liftProjector K X := by
  change (supportedLift K (𝟙 X)).comp (supportedLift K (𝟙 X)) = supportedLift K (𝟙 X)
  rw [← supportedLift_comp, Category.id_comp]

theorem liftProjector_adjoint (X : ProjectorImage bordisms partitionFunction traceFolds) :
    (liftProjector K X).adjoint = liftProjector K X := by
  unfold liftProjector
  rw [← lift_adjoint K X.isProjector.mem]
  apply (lift_eq_iff K _ _).mpr
  exact funext X.isProjector.self

theorem supportedLift_target (f : X ⟶ Y) :
    (liftProjector K Y).comp (supportedLift K f) = supportedLift K f := by
  change (supportedLift K (𝟙 Y)).comp (supportedLift K f) = _
  rw [← supportedLift_comp, Category.comp_id]

theorem supportedLift_source (f : X ⟶ Y) :
    (supportedLift K f).comp (liftProjector K X) = supportedLift K f := by
  change (supportedLift K f).comp (supportedLift K (𝟙 X)) = _
  rw [← supportedLift_comp, Category.id_comp]

/-- The realized Hilbert space of a projection object. -/
abbrev imageHilbert (X : ProjectorImage bordisms partitionFunction traceFolds) :=
    ↥(projSpace (liftProjector K X))

/-- The action on the projected Hilbert spaces. -/
def imageAction (f : X ⟶ Y) : imageHilbert K X →L[ℂ] imageHilbert K Y :=
  projRestrict (liftProjector K X) (liftProjector K Y) (supportedLift K f)

theorem imageAction_apply (f : X ⟶ Y) (x : imageHilbert K X) :
    (imageAction K f x : evolution.stateSpace Y.obj) = supportedLift K f x :=
  projRestrict_apply _ _ _ (supportedLift_target K f) x

theorem imageAction_id (X : ProjectorImage bordisms partitionFunction traceFolds) :
    imageAction K (𝟙 X) = ContinuousLinearMap.id ℂ (imageHilbert K X) :=
  projRestrict_self (liftProjector K X)

theorem imageAction_comp (f : X ⟶ Y) (g : Y ⟶ W) :
    imageAction K (f ≫ g) = (imageAction K g).comp (imageAction K f) := by
  unfold imageAction
  rw [supportedLift_comp]
  exact projRestrict_comp _ _ _ _ _ (supportedLift_target K f)

theorem imageAction_add (f g : X ⟶ Y) :
    imageAction K (f + g) = imageAction K f + imageAction K g := by
  unfold imageAction
  rw [supportedLift_add, projRestrict_add]

theorem imageAction_smul (c : ℂ) (f : X ⟶ Y) :
    imageAction K (c • f) = c • imageAction K f := by
  unfold imageAction
  rw [supportedLift_smul, projRestrict_smul]

theorem imageAction_dagger (f : X ⟶ Y) :
    imageAction K (imageDagger partitionFunction traceFolds f) = (imageAction K f).adjoint := by
  unfold imageAction
  rw [supportedLift_dagger, projRestrict_adjoint]

/-- The action as a linear map of morphism spaces. -/
def imageActionLinear (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    (X ⟶ Y) →ₗ[ℂ] (imageHilbert K X →L[ℂ] imageHilbert K Y) where
  toFun := imageAction K
  map_add' := imageAction_add K
  map_smul' := imageAction_smul K

theorem imageAction_norm (f : X ⟶ Y) : ‖imageAction K f‖ = ‖supportedLift K f‖ :=
  projRestrict_norm _ _ _ (liftProjector_idem K X) (liftProjector_adjoint K X)
    (supportedLift_source K f) (supportedLift_target K f)

theorem imageAction_norm_le (f : X ⟶ Y) : ‖imageAction K f‖ ≤ ‖f.val X.obj‖ := by
  rw [imageAction_norm]
  exact lift_norm_le K (show InBicommutant partitionFunction traceFolds f.val from f.property.1)

theorem imageAction_recover (f : X ⟶ Y) :
    (projInclusion (liftProjector K Y)).comp
      ((imageAction K f).comp (projRetract (liftProjector K X) (liftProjector_idem K X))) =
      supportedLift K f :=
  projRestrict_recover _ _ _ (liftProjector_idem K X)
    (supportedLift_source K f) (supportedLift_target K f)

theorem imageAction_injective : Function.Injective
    (fun f : X ⟶ Y => imageAction K f) := by
  intro f g h
  change imageAction K f = imageAction K g at h
  have hfg : supportedLift K f = supportedLift K g := by
    rw [← imageAction_recover K f, ← imageAction_recover K g, h]
  exact Subtype.ext ((lift_eq_iff K (show InBicommutant partitionFunction traceFolds f.val from f.property.1)
    (show InBicommutant partitionFunction traceFolds g.val from g.property.1)).mp hfg)

theorem imageAction_leftInverse (i : X ≅ Y) :
    Function.LeftInverse (imageAction K i.inv) (imageAction K i.hom) := by
  intro x
  rw [← ContinuousLinearMap.comp_apply, ← imageAction_comp, i.hom_inv_id,
    imageAction_id, ContinuousLinearMap.id_apply]

theorem imageAction_rightInverse (i : X ≅ Y) :
    Function.RightInverse (imageAction K i.inv) (imageAction K i.hom) :=
  imageAction_leftInverse K i.symm

theorem imageAction_surjective (i : X ≅ Y) :
    Function.Surjective (imageAction K i.hom) :=
  (imageAction_rightInverse K i).surjective

/-- A categorical isomorphism whose inverse is its dagger acts unitarily. -/
def imageActionUnitary (i : X ≅ Y) (hi : i.inv = imageDagger partitionFunction traceFolds i.hom) :
    imageHilbert K X ≃ₗᵢ[ℂ] imageHilbert K Y := by
  let E : imageHilbert K X ≃ₗ[ℂ] imageHilbert K Y :=
    { (imageAction K i.hom).toLinearMap with
      invFun := imageAction K i.inv
      left_inv := imageAction_leftInverse K i
      right_inv := imageAction_rightInverse K i }
  apply E.isometryOfInner
  intro x y
  change inner ℂ (imageAction K i.hom x) (imageAction K i.hom y) = _
  rw [← ContinuousLinearMap.adjoint_inner_right, ← imageAction_dagger, ← hi,
    imageAction_leftInverse K i y]

@[simp]
theorem imageActionUnitary_apply (i : X ≅ Y) (hi : i.inv = imageDagger partitionFunction traceFolds i.hom)
    (x : imageHilbert K X) :
    imageActionUnitary K i hi x = imageAction K i.hom x := rfl

@[simp]
theorem imageActionUnitary_symm_apply (i : X ≅ Y) (hi : i.inv = imageDagger partitionFunction traceFolds i.hom)
    (y : imageHilbert K Y) :
    (imageActionUnitary K i hi).symm y = imageAction K i.inv y := rfl

variable (traceFolds)

/-- Identity projections recover the original state spaces by inclusion. -/
def imageOfIdentityUnitary (A : Obj) :
    imageHilbert K (identityProjector partitionFunction traceFolds A) ≃ₗᵢ[ℂ] evolution.stateSpace A := by
  refine LinearIsometryEquiv.ofSurjective
    (projSpace (liftProjector K (identityProjector partitionFunction traceFolds A))).subtypeₗᵢ ?_
  intro y
  refine ⟨⟨y, (mem_projSpace _ _).mpr ?_⟩, rfl⟩
  exact DFunLike.congr_fun (lift_id traceFolds K A) y

@[simp]
theorem imageOfIdentityUnitary_apply (A : Obj) (x : imageHilbert K (identityProjector partitionFunction
    traceFolds A)) :
    imageOfIdentityUnitary traceFolds K A x = x.val := rfl

/-- On the original double-commutant category this action agrees with the lift. -/
theorem imageOfIdentityUnitary_naturality {A B : CBUvN bordisms partitionFunction traceFolds} (f : A ⟶ B)
    (x : imageHilbert K (identityProjector partitionFunction traceFolds A.obj)) :
    imageOfIdentityUnitary traceFolds K B.obj (imageAction K ((intoIdempotentCompletion partitionFunction
      traceFolds).map f) x) =
      lift K (show InBicommutant partitionFunction traceFolds f.val from f.property)
        (imageOfIdentityUnitary traceFolds K A.obj x) :=
  imageAction_apply K ((intoIdempotentCompletion partitionFunction traceFolds).map f) x

theorem imageOfIdentityUnitary_map {A B : Obj} (f : vNHom partitionFunction traceFolds A B)
    (x : evolution.stateSpace A) :
    imageOfIdentityUnitary traceFolds K B
      (imageAction K ((intoIdempotentCompletion partitionFunction traceFolds).map
        (show (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds) ⟶ ⟨B⟩ from f))
          ((imageOfIdentityUnitary traceFolds K A).symm x)) =
      lift K (show InBicommutant partitionFunction traceFolds f.val from f.property) x := by
  have h := imageOfIdentityUnitary_naturality traceFolds K
    (show (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds) ⟶ ⟨B⟩ from f)
      ((imageOfIdentityUnitary traceFolds K A).symm x)
  exact h.trans (congrArg (lift K (show InBicommutant partitionFunction traceFolds f.val from f.property))
    ((imageOfIdentityUnitary traceFolds K A).apply_symm_apply x))

/-- In the original state space the splitting inclusion is the subspace inclusion. -/
theorem imageOfIdentityUnitary_ι (X : ProjectorImage bordisms partitionFunction traceFolds)
    (x : imageHilbert K X) :
    imageOfIdentityUnitary traceFolds K X.obj (imageAction K (imageι partitionFunction traceFolds X) x) =
      projInclusion (liftProjector K X) x :=
  (imageAction_apply K (imageι partitionFunction traceFolds X) x).trans (projSpace_fixed _ x)

/-- The splitting retraction is the original projection with restricted codomain. -/
theorem imageOfIdentityUnitary_π (X : ProjectorImage bordisms partitionFunction traceFolds)
    (x : imageHilbert K (identityProjector partitionFunction traceFolds X.obj)) :
    imageAction K (imageπ partitionFunction traceFolds X) x =
      projRetract (liftProjector K X) (liftProjector_idem K X) (imageOfIdentityUnitary traceFolds K X.obj x) :=
  Subtype.ext (imageAction_apply K (imageπ partitionFunction traceFolds X) x)

/-- The functor of realized projection ranges for the supplied hom-ket data. -/
def projectionFunctor : ProjectorImage bordisms partitionFunction traceFolds ⥤ HilbertObject.{h} where
  obj X := ⟨imageHilbert K X⟩
  map f := imageAction K f
  map_id X := imageAction_id K X
  map_comp f g := imageAction_comp K f g

instance projectionFunctor_faithful : (projectionFunctor traceFolds K).Faithful where
  map_injective := by
    intro X Y f g h
    exact imageAction_injective K (X := X) (Y := Y) h

instance projectionFunctor_additive : (projectionFunctor traceFolds K).Additive where
  map_add := by
    intro X Y f g
    exact imageAction_add K f g

instance projectionFunctor_linear : Functor.Linear ℂ (projectionFunctor traceFolds K) where
  map_smul f c := imageAction_smul K c f

theorem projectionFunctor_dagger (f : X ⟶ Y) :
    (projectionFunctor traceFolds K).map (imageDagger partitionFunction traceFolds f) =
      HilbertObject.dagger ((projectionFunctor traceFolds K).map f) :=
  imageAction_dagger K f

end TracePairingData.EuclideanEvolution
end Wormholes
