module

public import WStar.UnitaryTransport

/-!
# Laws of the transported unitary equivalence

Collect the unitary, monoidal and tensorator identities for use
with concrete equivalences. The tensor products and comparison
morphisms are Mathlib's transported ones throughout.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti

namespace WStar.UnitaryTransport

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [SymmetricCategory C]
  [DaggerCategory C] [DaggerCategory D] (e : C ≌ D)

/-- The full set of unitary comparisons, with explicit formulas
for the monoidal structure maps. -/
structure Laws : Prop where
  coherence :
    letI := Monoidal.transport e
    letI := symmetric e
    UnitaryCoherence D
  forward_unitary :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := forward e
    IsUnitary (ε e.functor) ∧ ∀ X Y, IsUnitary (μ e.functor X Y)
  backward_unitary :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := backward e
    IsUnitary (ε e.inverse) ∧ ∀ X Y, IsUnitary (μ e.inverse X Y)
  monoidal_unit :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := forward e
    letI := backward e
    NatTrans.IsMonoidal e.unit
  monoidal_counit :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := forward e
    letI := backward e
    NatTrans.IsMonoidal e.counit
  unit :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := forward e
    ε e.functor = 𝟙 (e.functor.obj (𝟙_ C))
  tensorator (X Y : C) :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := forward e
    μ e.functor X Y = e.functor.map (e.unitIso.inv.app X ⊗ₘ e.unitIso.inv.app Y)
  inverse_unit :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := backward e
    ε e.inverse = e.unitIso.hom.app (𝟙_ C)
  inverse_tensorator (X Y : D) :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := backward e
    μ e.inverse X Y = e.unitIso.hom.app (e.inverse.obj X ⊗ e.inverse.obj Y)

theorem laws [e.functor.PreservesDagger] [Preadditive C] [Linear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
    {preduals : Presentation C} (tensorAction : preduals.TensorAction) (u : UnitaryCoherence C)
    (hu : ∀ X, e.unitIso.inv.app X = dagger (e.unitIso.hom.app X))
    (hc : ∀ X, e.counitIso.inv.app X = dagger (e.counitIso.hom.app X)) : Laws e where
  coherence := coherence e hu tensorAction hc u
  forward_unitary := forward_unitary e hu tensorAction
  backward_unitary := backward_unitary e hu
  monoidal_unit := monoidal_unit e
  monoidal_counit := monoidal_counit e
  unit := forward_unit e
  tensorator := forward_tensor e
  inverse_unit := backward_unit e
  inverse_tensorator := backward_tensor e

end WStar.UnitaryTransport
