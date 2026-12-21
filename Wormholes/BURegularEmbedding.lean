module

public import Wormholes.BURegularVectors
public import Wormholes.BUImageTensor
public import Wormholes.BUAtomic

/-!
# Hilbert–Schmidt morphisms in 𝒞_BU

The inclusion is continuous from the Hilbert–Schmidt norm to the
operator norm. Composing a Hilbert–Schmidt morphism on either side
with a bounded morphism again gives a Hilbert–Schmidt morphism.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {A B V : Obj}
    (cylinders : bordisms.CylinderSemigroup)

local notation "I[" A "]" => identityProjector partitionFunction traceFolds A
local notation "E[" A "]" => ofProjector (identityProjector partitionFunction traceFolds A)

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 80000

variable (partitionFunction traceFolds)

/-- The regular embedding on all completed vectors. -/
def regularMap (A B : Obj) :
    bordisms.HSHom partitionFunction A B →L[ℂ] (ofProjector.{w} I[A] ⟶ ofProjector.{w} I[B]) :=
  (imageHomEquiv.{w} I[A] I[B]).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (LinearMap.mkContinuous
      ({ toFun := regularArrow partitionFunction traceFolds
         map_add' := regularArrow_add partitionFunction traceFolds
         map_smul' := regularArrow_smul partitionFunction traceFolds } : bordisms.HSHom partitionFunction A
           B →ₗ[ℂ] (I[A] ⟶ I[B]))
      1 (fun x => by rw [one_mul]; exact regularArrow_norm_le partitionFunction traceFolds x))

variable {partitionFunction traceFolds}

theorem regularMap_apply (x : bordisms.HSHom partitionFunction A B) :
    regularMap.{w} partitionFunction traceFolds A B x = imageMap (regularArrow partitionFunction traceFolds
      x) := rfl

include cylinders in
theorem regularMap_injective (partitionFunction traceFolds) (A B : Obj) :
    Function.Injective (regularMap.{w} (bordisms := bordisms) partitionFunction traceFolds A B) := by
  intro x y h
  exact regularArrow_injective partitionFunction traceFolds cylinders
    ((imageHomEquiv.{w} (identityProjector partitionFunction traceFolds A)
      (identityProjector partitionFunction traceFolds B)).injective h)

theorem regularMap_comp (x : bordisms.HSHom partitionFunction A B) (y : bordisms.HSHom partitionFunction B V) :
    regularMap.{w} partitionFunction traceFolds A V (compose partitionFunction traceFolds A B V y x) =
      regularMap partitionFunction traceFolds A B x ≫ regularMap partitionFunction traceFolds B V y := by
  rw [regularMap_apply, regularArrow_comp, imageMap_comp]
  rfl

theorem regularMap_dagger (x : bordisms.HSHom partitionFunction A B) :
    regularMap.{w} partitionFunction traceFolds B A (bordisms.dagger partitionFunction x) =
      dagger (regularMap partitionFunction traceFolds A B x) := by
  rw [regularMap_apply, regularArrow_dagger, imageMap_dagger]
  rfl

theorem regularMap_post (x : bordisms.HSHom partitionFunction A B) (f : ofProjector.{w} I[B] ⟶ E[V]) :
    regularMap.{w} partitionFunction traceFolds A V ((imageCompress f).val A x) =
      regularMap partitionFunction traceFolds A B x ≫ f := by
  have h : regularArrow partitionFunction traceFolds ((imageCompress f).val A x) =
      regularArrow partitionFunction traceFolds x ≫ imageCompress f :=
    Subtype.ext (multiplier_regularL_family partitionFunction traceFolds (imageCompress f).property.1 x)
  erw [regularMap_apply, h, imageMap_comp, imageMap_compress]
  rfl

theorem regularMap_pre (x : bordisms.HSHom partitionFunction A B) (f : ofProjector.{w} I[V] ⟶ E[A]) :
    regularMap.{w} partitionFunction traceFolds V B (bordisms.dagger partitionFunction ((imageCompress
      (dagger f)).val B (bordisms.dagger partitionFunction x))) =
      f ≫ regularMap partitionFunction traceFolds A B x := by
  erw [regularMap_dagger, regularMap_post, regularMap_dagger, dagger_comp, dagger_dagger, dagger_dagger]

end Wormholes.TracePairingData.CBU
