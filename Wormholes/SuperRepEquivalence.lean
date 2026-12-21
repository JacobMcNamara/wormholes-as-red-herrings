module

public import Wormholes.RepresentationConcrete
public import WStar.TransportLaws
public import WStar.UnitaryRepPresentation

/-!
# A concrete symmetric W*-tensor equivalence with super representations

The chosen central element can have order one. The two tensor structures
below specify Hilbert tensor products on images and on all representations
respectively. Their agreement is tested on the tensor unit and pure vectors.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti SuperHilbert

namespace Wormholes

universe h
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [∀ X Y : C, Norm (X ⟶ Y)] [MonoidalCategory C] [SymmetricCategory C]
  (targetStructure : WStar.Presentation C) (L : C ≌ UnitaryRep.{h} Γ)
  (z : Γ) (hz : z * z = 1)

set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 60000

/-- Normal dagger equivalence with the usual graded Hilbert tensor on the
representation category, for the given equivalence and symmetry. -/
structure SuperRepEquivalence : Prop where
  normal : targetStructure.Normal (UnitaryRep.presentation Γ) L.functor
  inverse_normal : (UnitaryRep.presentation Γ).Normal targetStructure L.inverse
  preserves : L.functor.PreservesDagger
  inverse_preserves : L.inverse.PreservesDagger
  unit : ∀ X, L.unitIso.inv.app X = dagger (L.unitIso.hom.app X)
  counit : ∀ X, L.counitIso.inv.app X = dagger (L.counitIso.hom.app X)
  tensor : WStar.UnitaryTransport.Laws L
  normal_tensor :
    letI := Monoidal.transport L
    (UnitaryRep.presentation.{h} Γ).TensorAction
  concrete :
    letI := Monoidal.transport L
    letI := WStar.UnitaryTransport.symmetric L
    letI := WStar.UnitaryTransport.forward L
    ∃ d : RepresentationTensor L.functor z hz,
    ∃ r : RepresentationTensor (𝟭 (UnitaryRep.{h} Γ)) z hz,
      (ε L.functor).val (r.unit 1) = d.unit 1 ∧
      ∀ A B (x : (L.functor.obj A).space) (y : (L.functor.obj B).space),
        (μ L.functor A B).val ((r.pair (L.functor.obj A) (L.functor.obj B)).pure x y) =
          (d.pair A B).pure x y

/-- A tensor description on the lifted functor determines one on all
representations. This step uses the unitary counit on arbitrary objects. -/
theorem superRepEquivalence_of_tensor
    [L.functor.PreservesDagger] [L.inverse.PreservesDagger]
    (n : targetStructure.Normal (UnitaryRep.presentation Γ) L.functor)
    (ni : (UnitaryRep.presentation Γ).Normal targetStructure L.inverse)
    (u : ∀ X, L.unitIso.inv.app X = dagger (L.unitIso.hom.app X))
    (c : ∀ X, L.counitIso.inv.app X = dagger (L.counitIso.hom.app X))
    (t : WStar.UnitaryTransport.Laws L)
    (nt : letI := Monoidal.transport L
          (UnitaryRep.presentation.{h} Γ).TensorAction)
    (d : RepresentationTensor L.functor z hz) :
    SuperRepEquivalence targetStructure L z hz where
  normal := n
  inverse_normal := ni
  preserves := inferInstance
  inverse_preserves := inferInstance
  unit := u
  counit := c
  tensor := t
  normal_tensor := nt
  concrete := by
    let := Monoidal.transport L
    let := WStar.UnitaryTransport.symmetric L
    let := WStar.UnitaryTransport.forward L
    refine ⟨d, RepresentationTensor.onRepresentations L c d, ?_,
      RepresentationTensor.forward_pure L c d⟩
    rw [WStar.UnitaryTransport.forward_unit L]
    rfl

end Wormholes
