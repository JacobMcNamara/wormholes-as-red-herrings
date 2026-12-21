module

public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import WStar.TensorGenerators
public import WStar.NormalFaithful

/-!
# Transport of separately normal tensor products

Mathlib transports a symmetric monoidal category along an equivalence.
For a normal linear dagger equivalence this keeps the tensor product
bilinear, separately normal and compatible with the dagger. The
definitions are on the original target type and use its given hom
preduals.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace WStar.UnitaryTransport

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  (e : C ≌ D)

section Symmetric

variable [SymmetricCategory C]

@[instance_reducible]
def symmetric : letI := Monoidal.transport e; SymmetricCategory D :=
  (inferInstance : SymmetricCategory (Monoidal.Transported e))

@[instance_reducible]
def forward : letI := Monoidal.transport e; letI := symmetric e; e.functor.Braided :=
  (inferInstance : (Monoidal.equivalenceTransported e).functor.Braided)

@[instance_reducible]
def backward : letI := Monoidal.transport e; letI := symmetric e; e.inverse.Braided :=
  (inferInstance : (Monoidal.equivalenceTransported e).inverse.Braided)

theorem monoidal_unit :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := forward e
    letI := backward e
    NatTrans.IsMonoidal e.unit :=
  (inferInstance : NatTrans.IsMonoidal (Monoidal.equivalenceTransported e).unit)

theorem monoidal_counit :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := forward e
    letI := backward e
    NatTrans.IsMonoidal e.counit :=
  (inferInstance : NatTrans.IsMonoidal (Monoidal.equivalenceTransported e).counit)

end Symmetric

variable [Preadditive C] [Preadditive D] [e.functor.Additive]

section Linear

variable [MonoidalPreadditive C]

theorem preadditive : letI := Monoidal.transport e; MonoidalPreadditive D := by
  let := Monoidal.transport e
  constructor
  · intro X Y Z
    change e.functor.map (e.inverse.obj X ◁ e.inverse.map (0 : Y ⟶ Z)) = 0
    rw [e.inverse.map_zero, MonoidalPreadditive.whiskerLeft_zero, e.functor.map_zero]
  · intro X Y Z
    change e.functor.map (e.inverse.map (0 : Y ⟶ Z) ▷ e.inverse.obj X) = 0
    rw [e.inverse.map_zero, MonoidalPreadditive.zero_whiskerRight, e.functor.map_zero]
  · intro X Y Z f g
    change e.functor.map (e.inverse.obj X ◁ e.inverse.map (f + g)) = _
    rw [e.inverse.map_add, MonoidalPreadditive.whiskerLeft_add, e.functor.map_add]
    rfl
  · intro X Y Z f g
    change e.functor.map (e.inverse.map (f + g) ▷ e.inverse.obj X) = _
    rw [e.inverse.map_add, MonoidalPreadditive.add_whiskerRight, e.functor.map_add]
    rfl

variable [Linear ℂ C] [Linear ℂ D] [MonoidalLinear ℂ C] [e.functor.Linear ℂ]

theorem linear : letI := Monoidal.transport e; letI := preadditive e; MonoidalLinear ℂ D := by
  let := Monoidal.transport e
  let := preadditive e
  constructor
  · intro X Y Z r f
    change e.functor.map (e.inverse.obj X ◁ e.inverse.map (r • f)) = _
    rw [e.inverse.map_smul, MonoidalLinear.whiskerLeft_smul, e.functor.map_smul]
    rfl
  · intro r Y Z f X
    change e.functor.map (e.inverse.map (r • f) ▷ e.inverse.obj X) = _
    rw [e.inverse.map_smul, MonoidalLinear.smul_whiskerRight, e.functor.map_smul]
    rfl

end Linear

variable [Linear ℂ C] [Linear ℂ D] [e.functor.Linear ℂ]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [CStarCategory C] [DaggerCategory D] [DaggerPreadditive D] [DaggerLinear ℂ D]
  [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D] [e.functor.PreservesDagger]
  [e.inverse.PreservesDagger] {preduals₁ : Presentation C} {preduals₂ : Presentation D}

theorem tensorAction (n : preduals₁.Normal preduals₂ e.functor) (tensorStructure : preduals₁.TensorAction) :
    letI := Monoidal.transport e; preduals₂.TensorAction := by
  let := Monoidal.transport e
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro X
    exact n.comp ((tensorStructure.left (e.inverse.obj X)).comp (n.inverse e))
  · intro X
    exact n.comp ((tensorStructure.right (e.inverse.obj X)).comp (n.inverse e))
  · intro X Y Z T f g
    change dagger (e.functor.map (e.inverse.map f ⊗ₘ e.inverse.map g)) =
      e.functor.map (e.inverse.map (dagger f) ⊗ₘ e.inverse.map (dagger g))
    rw [← e.functor.map_dagger, tensorStructure.adjoint, e.inverse.map_dagger, e.inverse.map_dagger]

end WStar.UnitaryTransport
