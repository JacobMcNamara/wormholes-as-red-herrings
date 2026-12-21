module

public import Wormholes.Projectors
public import Wormholes.VonNeumannDagger
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# The idempotent completion of 𝒞_BU^vN (§7.4)

For a projector P ∈ 𝒜_A, adjoin its formal image im(P). A morphism
im(P) → im(Q) is an f ∈ 𝒞_BU^vN(A → B) with Qf = f = fP,
as in (7.45)–(7.46). Composition and † are inherited from 𝒞_BU^vN.
The identity of im(P) is P. The maps i and π of (7.39) are both
represented by P, with different sources and targets.

The inclusion sends B to im(id_B). Arbitrary orthogonal direct sums
enter the W*-Cauchy completion in (7.48)–(7.49).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- The formal image im(P) of one projector P ∈ 𝒜_B.
The field `obj` records the spatial manifold B on which P acts. -/
structure ProjectorImage (bordisms : TracePairingData reflection) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) where
  obj : Obj
  projector : bordisms.LeftFamily partitionFunction obj obj
  isProjector : IsProjector partitionFunction traceFolds projector

/-- The subspace Q 𝒞_BU^vN(A → B) P in (7.45). -/
def supportedSubmodule (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    Submodule ℂ (bordisms.LeftFamily partitionFunction X.obj Y.obj) where
  carrier := {f | InBicommutant partitionFunction traceFolds f ∧
    (∀ A x, Y.projector A (f A x) = f A x) ∧
    (∀ A x, f A (X.projector A x) = f A x)}
  zero_mem' := by
    refine ⟨inBicommutant_zero partitionFunction traceFolds, ?_, ?_⟩ <;> intro A x <;> simp
  add_mem' := by
    intro f g hf hg
    refine ⟨inBicommutant_add partitionFunction traceFolds hf.1 hg.1, ?_, ?_⟩
    · intro A x
      simp only [Pi.add_apply, add_apply, map_add, hf.2.1, hg.2.1]
    · intro A x
      simp only [Pi.add_apply, add_apply, hf.2.2, hg.2.2]
  smul_mem' := by
    intro c f hf
    refine ⟨inBicommutant_smul partitionFunction traceFolds c hf.1, ?_, ?_⟩
    · intro A x
      simp only [Pi.smul_apply, smul_apply, map_smul, hf.2.1]
    · intro A x
      simp only [Pi.smul_apply, smul_apply, hf.2.2]

/-- The identity at a projection object is that projection itself. -/
instance imageCategory : Category (ProjectorImage bordisms partitionFunction traceFolds) where
  Hom X Y := supportedSubmodule partitionFunction traceFolds X Y
  id X := ⟨X.projector, X.isProjector.mem, X.isProjector.idem, X.isProjector.idem⟩
  comp f g := ⟨fun A => (g.val A).comp (f.val A),
    inBicommutant_comp partitionFunction traceFolds f.property.1 g.property.1,
    fun A x => g.property.2.1 A (f.val A x),
    fun A x => congrArg (g.val A) (f.property.2.2 A x)⟩
  id_comp f := by
    apply Subtype.ext
    funext A
    ext x
    exact f.property.2.2 A x
  comp_id f := by
    apply Subtype.ext
    funext A
    ext x
    exact f.property.2.1 A x
  assoc f g h := by
    apply Subtype.ext
    funext A
    ext x
    rfl

/-- The additive structure is inherited from the supported-arrow submodules. -/
instance imagePreadditive : Preadditive (ProjectorImage bordisms partitionFunction traceFolds) where
  homGroup X Y := inferInstanceAs (AddCommGroup (supportedSubmodule partitionFunction traceFolds X Y))
  add_comp X Y V f f' g := by
    apply Subtype.ext
    funext A
    ext x
    change g.val A (f.val A x + f'.val A x) = g.val A (f.val A x) + g.val A (f'.val A x)
    exact map_add (g.val A) _ _
  comp_add X Y V f g g' := by
    apply Subtype.ext
    funext A
    ext x
    rfl

/-- Supported-arrow composition is complex bilinear. -/
instance imageLinear : Linear ℂ (ProjectorImage bordisms partitionFunction traceFolds) where
  homModule X Y := inferInstanceAs (Module ℂ (supportedSubmodule partitionFunction traceFolds X Y))
  smul_comp X Y V c f g := by
    apply Subtype.ext
    funext A
    ext x
    change g.val A (c • f.val A x) = c • g.val A (f.val A x)
    exact map_smul (g.val A) _ _
  comp_smul X Y V f c g := by
    apply Subtype.ext
    funext A
    ext x
    rfl

/-- Taking adjoints reverses both support conditions. -/
def imageDagger {X Y : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y) : Y ⟶ X := by
  refine ⟨leftFamilyAdjoint partitionFunction f.val, inBicommutant_adjoint partitionFunction traceFolds
    f.property.1, ?_, ?_⟩
  · intro A x
    have h : (f.val A).comp (X.projector A) = f.val A :=
      ContinuousLinearMap.ext (f.property.2.2 A)
    have ha := congrArg ContinuousLinearMap.adjoint h
    rw [ContinuousLinearMap.adjoint_comp, X.isProjector.self] at ha
    exact DFunLike.congr_fun ha x
  · intro A x
    have h : (Y.projector A).comp (f.val A) = f.val A :=
      ContinuousLinearMap.ext (f.property.2.1 A)
    have ha := congrArg ContinuousLinearMap.adjoint h
    rw [ContinuousLinearMap.adjoint_comp, Y.isProjector.self] at ha
    exact DFunLike.congr_fun ha x

@[simp]
theorem imageDagger_apply {X Y : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y) (A : Obj) :
    (imageDagger partitionFunction traceFolds f).val A = (f.val A).adjoint := rfl

@[simp]
theorem imageDagger_invol {X Y : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y) :
    imageDagger partitionFunction traceFolds (imageDagger partitionFunction traceFolds f) = f := by
  apply Subtype.ext
  funext A
  exact ContinuousLinearMap.adjoint_adjoint (f.val A)

@[simp]
theorem imageDagger_id (X : ProjectorImage bordisms partitionFunction traceFolds) :
    imageDagger partitionFunction traceFolds (𝟙 X) = 𝟙 X := by
  apply Subtype.ext
  funext A
  exact X.isProjector.self A

@[simp]
theorem imageDagger_comp {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y) (g : Y ⟶ V) :
    imageDagger partitionFunction traceFolds (f ≫ g) = imageDagger partitionFunction traceFolds g ≫
      imageDagger partitionFunction traceFolds f := by
  apply Subtype.ext
  funext A
  exact ContinuousLinearMap.adjoint_comp (g.val A) (f.val A)

@[simp]
theorem imageDagger_zero (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    imageDagger partitionFunction traceFolds (0 : X ⟶ Y) = 0 := by
  apply Subtype.ext
  funext A
  exact map_zero ContinuousLinearMap.adjoint

@[simp]
theorem imageDagger_add {X Y : ProjectorImage bordisms partitionFunction traceFolds} (f g : X ⟶ Y) :
    imageDagger partitionFunction traceFolds (f + g) = imageDagger partitionFunction traceFolds f +
      imageDagger partitionFunction traceFolds g := by
  apply Subtype.ext
  funext A
  exact map_add ContinuousLinearMap.adjoint (f.val A) (g.val A)

@[simp]
theorem imageDagger_smul {X Y : ProjectorImage bordisms partitionFunction traceFolds} (c : ℂ) (f : X ⟶ Y) :
    imageDagger partitionFunction traceFolds (c • f) = star c • imageDagger partitionFunction traceFolds f := by
  apply Subtype.ext
  funext A
  exact ContinuousLinearMap.adjoint.map_smulₛₗ c (f.val A)

/-- An original object, equipped with the identity projection. -/
def identityProjector (A : Obj) : ProjectorImage bordisms partitionFunction traceFolds where
  obj := A
  projector := fun X => ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction X A)
  isProjector :=
    { mem := inBicommutant_id partitionFunction traceFolds A
      idem := fun _X _x => rfl
      self := fun _X => ContinuousLinearMap.adjoint_id }

/-- The fully faithful inclusion B ↦ im(id_B). -/
def intoIdempotentCompletion : CBUvN bordisms partitionFunction traceFolds ⥤ ProjectorImage bordisms
    partitionFunction traceFolds where
  obj X := identityProjector partitionFunction traceFolds X.obj
  map f := ⟨f.val, f.property, fun _A _x => rfl, fun _A _x => rfl⟩
  map_id _X := rfl
  map_comp _f _g := rfl

instance intoIdempotentCompletion_faithful : (intoIdempotentCompletion partitionFunction traceFolds
    (bordisms := bordisms)).Faithful where
  map_injective := by
    intro X Y f g h
    apply Subtype.ext
    exact congrArg (fun k : identityProjector partitionFunction traceFolds X.obj ⟶
      identityProjector partitionFunction traceFolds Y.obj => k.val) h

instance intoIdempotentCompletion_full : (intoIdempotentCompletion partitionFunction traceFolds (bordisms :=
    bordisms)).Full where
  map_surjective f := ⟨⟨f.val, f.property.1⟩, rfl⟩

/-- Regard a projection as an endomorphism of its original boundary object. -/
def projectorEnd {A : Obj} (leftFamily : bordisms.LeftFamily partitionFunction A A)
    (hp : IsProjector partitionFunction traceFolds leftFamily) :
    (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds) ⟶ ⟨A⟩ := ⟨leftFamily, hp.mem⟩

/-- i ∶ im(P) → B in (7.39). -/
def imageι (X : ProjectorImage bordisms partitionFunction traceFolds) : X ⟶
    identityProjector partitionFunction traceFolds X.obj :=
  ⟨X.projector, X.isProjector.mem, fun _A _x => rfl, X.isProjector.idem⟩

/-- π = i† ∶ B → im(P) in (7.39). -/
def imageπ (X : ProjectorImage bordisms partitionFunction traceFolds) : identityProjector partitionFunction
    traceFolds X.obj ⟶ X :=
  ⟨X.projector, X.isProjector.mem, X.isProjector.idem, fun _A _x => rfl⟩

@[simp]
theorem imageι_π (X : ProjectorImage bordisms partitionFunction traceFolds) :
    imageι partitionFunction traceFolds X ≫ imageπ partitionFunction traceFolds X = 𝟙 X := by
  apply Subtype.ext
  funext A
  ext x
  exact X.isProjector.idem A x

@[simp]
theorem imageπ_ι (X : ProjectorImage bordisms partitionFunction traceFolds) :
    imageπ partitionFunction traceFolds X ≫ imageι partitionFunction traceFolds X =
      (intoIdempotentCompletion partitionFunction traceFolds).map (projectorEnd partitionFunction traceFolds
        X.projector X.isProjector) := by
  apply Subtype.ext
  funext A
  ext x
  exact X.isProjector.idem A x

/-- Every self-adjoint idempotent on an original object has an explicit
splitting in the projection category. -/
theorem projector_splits {A : Obj} (leftFamily : bordisms.LeftFamily partitionFunction A A)
    (hp : IsProjector partitionFunction traceFolds leftFamily) :
    ∃ (X : ProjectorImage bordisms partitionFunction traceFolds) (i : X ⟶ identityProjector partitionFunction
      traceFolds A)
      (r : identityProjector partitionFunction traceFolds A ⟶ X),
      i ≫ r = 𝟙 X ∧ r ≫ i = (intoIdempotentCompletion partitionFunction traceFolds).map (projectorEnd
        partitionFunction traceFolds leftFamily hp) := by
  let X : ProjectorImage bordisms partitionFunction traceFolds := ⟨A, leftFamily, hp⟩
  exact ⟨X, imageι partitionFunction traceFolds X, imageπ partitionFunction traceFolds X,
    imageι_π partitionFunction traceFolds X, imageπ_ι partitionFunction traceFolds X⟩

end Wormholes.TracePairingData
