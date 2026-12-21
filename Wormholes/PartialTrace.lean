module

public import Wormholes.KetAdjoints
public import Wormholes.GramTransport
public import Wormholes.PartialDualityTrace
public import Wormholes.SwapUnit

/-!
# Partial traces in 𝒞_BU^fd (§8.2)

Use Frobenius reciprocity to send 1_{X ⊔ V} to
ε_X ∶ (X ⊔ V) ⊔ V̄ → X. For a morphism X ⊔ V → Y ⊔ V,
take the trace over V by composing with ε_X† and ε_Y
after tensoring the morphism with 1_{V̄}. The calculation
uses the Hilbert–Schmidt projectors for X, Y and V directly.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical


theorem ProjectorImage.HSProjector.outKet_inner_ext {X Y : ProjectorImage bordisms partitionFunction traceFolds}
    (x : X.HSProjector) {f g : X ⟶ Y}
    (h : ∀ d : X ⟶ Y, inner ℂ (x.outKet d) (x.outKet f) =
      inner ℂ (x.outKet d) (x.outKet g)) : f = g := by
  apply x.outKet_injective
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  have he : x.outKet f - x.outKet g = x.outKet (f-g) := (map_sub (x.outKetLinear Y) f g).symm
  rw [inner_sub_right, he, h, sub_self]

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

/-- Counit of (− ⊔ V̄) ⊣ (− ⊔ V), obtained from the identity of X ⊔ V. -/
def rightDualityCounit : symmetricLaws.prod (symmetricLaws.prod X V) (symmetricLaws.dualObj v) ⟶ X :=
  symmetricLaws.dualizeRightOutputEquiv (symmetricLaws.prodHSProjector x v) x v (𝟙 _)

theorem dualizeRightOutput_tensor_id (f : X ⟶ Y) :
    symmetricLaws.dualizeRightOutputEquiv (symmetricLaws.prodHSProjector x v) y v (symmetricLaws.tensorMap f
      (𝟙 V)) = symmetricLaws.rightDualityCounit x v ≫ f := by
  have he := symmetricLaws.dualizeRightOutputEquiv_natural (symmetricLaws.prodHSProjector x v) x v
    (symmetricLaws.prodHSProjector x v) y
    (𝟙 _) (𝟙 _) f (𝟙 V)
  simpa only [rightDualityCounit, symmetricLaws.dualEndHom_id, tensorMap,
    TensorData.PartialComposition.tensorHom_id,
    Category.id_comp] using he

theorem dualizeRightOutput_comp_counit (g : symmetricLaws.prod X V ⟶ symmetricLaws.prod Y V) :
    symmetricLaws.dualizeRightOutputEquiv (symmetricLaws.prodHSProjector x v) y v g =
      symmetricLaws.tensorMap g (𝟙 (symmetricLaws.dualObj v)) ≫ symmetricLaws.rightDualityCounit y v := by
  have he := symmetricLaws.dualizeRightOutputEquiv_natural (symmetricLaws.prodHSProjector y v) y v
    (symmetricLaws.prodHSProjector x v) y
    g (𝟙 _) (𝟙 _) (𝟙 V)
  simpa only [rightDualityCounit, symmetricLaws.dualEndHom_id, tensorMap,
    TensorData.PartialComposition.tensorHom_id,
    Category.comp_id, Category.id_comp] using he

def rightTrace : (symmetricLaws.prod X V ⟶ symmetricLaws.prod Y V) →ₗ[ℂ] (X ⟶ Y) where
  toFun g := imageDagger partitionFunction traceFolds (symmetricLaws.rightDualityCounit x v) ≫
    symmetricLaws.dualizeRightOutputEquiv (symmetricLaws.prodHSProjector x v) y v g
  map_add' _ _ := by rw [map_add, Preadditive.comp_add]
  map_smul' _ _ := by rw [map_smul, Linear.comp_smul, RingHom.id_apply]

theorem rightTrace_counit (g : symmetricLaws.prod X V ⟶ symmetricLaws.prod Y V) :
    symmetricLaws.rightTrace x y v g = imageDagger partitionFunction traceFolds
      (symmetricLaws.rightDualityCounit x v) ≫
      symmetricLaws.tensorMap g (𝟙 (symmetricLaws.dualObj v)) ≫ symmetricLaws.rightDualityCounit y v :=
  congrArg (fun u => imageDagger partitionFunction traceFolds (symmetricLaws.rightDualityCounit x v) ≫ u)
    (symmetricLaws.dualizeRightOutput_comp_counit x y v g)

theorem rightTrace_pairing (f : X ⟶ Y) (g : symmetricLaws.prod X V ⟶ symmetricLaws.prod Y V) :
    inner ℂ (x.outKet f) (x.outKet (symmetricLaws.rightTrace x y v g)) =
      inner ℂ ((symmetricLaws.prodHSProjector x v).outKet (symmetricLaws.tensorMap f (𝟙 V)))
        ((symmetricLaws.prodHSProjector x v).outKet g) := by
  rw [← symmetricLaws.dualizeRightOutputEquiv_inner (symmetricLaws.prodHSProjector x v) y v,
    symmetricLaws.dualizeRightOutput_tensor_id x y v]
  exact (x.outKet_inner_precomp cylinders (symmetricLaws.prodHSProjector (symmetricLaws.prodHSProjector x v)
    (symmetricLaws.dualHSProjector v))
    y (symmetricLaws.rightDualityCounit x v) f _).symm

def leftTrace : (symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) →ₗ[ℂ] (X ⟶ Y) where
  toFun g := symmetricLaws.rightTrace x y v ((symmetricLaws.swapIso v x).inv ≫ g ≫
    (symmetricLaws.swapIso v y).hom)
  map_add' _ _ := by rw [Preadditive.add_comp, Preadditive.comp_add, map_add]
  map_smul' _ _ := by rw [Linear.smul_comp, Linear.comp_smul, map_smul, RingHom.id_apply]

theorem leftTrace_pairing (f : X ⟶ Y) (g : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    inner ℂ (x.outKet f) (x.outKet (symmetricLaws.leftTrace x y v g)) =
      inner ℂ ((symmetricLaws.prodHSProjector v x).outKet (symmetricLaws.tensorMap (𝟙 V) f))
        ((symmetricLaws.prodHSProjector v x).outKet g) := by
  have he := (symmetricLaws.prodHSProjector v x).outKet_inner_transport cylinders
    (symmetricLaws.prodHSProjector x v)
    (symmetricLaws.prodHSProjector v y) (symmetricLaws.swapIso v x) (symmetricLaws.swapIso v y)
      (symmetricLaws.swapIso_unitary v x)
    (symmetricLaws.swapIso_unitary v y) (symmetricLaws.tensorMap (𝟙 V) f) g
  have hswap : symmetricLaws.tensorMap (𝟙 V) f ≫ (symmetricLaws.swapIso v y).hom =
      (symmetricLaws.swapIso v x).hom ≫ symmetricLaws.tensorMap f (𝟙 V) := symmetricLaws.swapIso_natural v
        x v y _ _
  rw [hswap, Iso.inv_hom_id_assoc] at he
  exact (symmetricLaws.rightTrace_pairing x y v f _).trans he

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
