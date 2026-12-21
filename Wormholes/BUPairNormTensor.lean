module

public import Wormholes.BUPairNorm
public import Wormholes.BUScaleTensor
public import Wormholes.BUTensorCoevNorm
public import Wormholes.BUProductCapNorm

/-!
# Normalization of Mathlib tensor pairings

In a dagger category with unitary associators and unitors, composing
or tensoring scaled isometries multiplies the squared scales. The two
directions of the dagger give the coevaluation and evaluation calculations separately.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 35000
set_option synthInstance.maxHeartbeats 80000

private theorem scaleNorm_product {K : Type*} [Category* K] [MonoidalCategory K]
    (N : ∀ {A B : K}, ExactPairing A B → ℂ → Prop)
    (O I : ∀ {A B : K}, (A ⟶ B) → ℂ → Prop)
    (ho : ScaleLaws O) (hi : ScaleLaws I)
    (eq : ∀ {A B : K} (p : ExactPairing A B) (r : ℂ),
      N p r ↔ O p.coevaluation' r ∧ I p.evaluation' r)
    {A B D E : K} (p : ExactPairing A B) (q : ExactPairing D E) (r s : ℂ)
    (hp : N p r) (hq : N q s) :
    N (@ExactPairing.tensor _ _ _ A D B E p q) (r * s) := by
  have hl := (eq p r).mp hp
  have hr := (eq q s).mp hq
  exact (eq _ _).mpr ⟨ho.tensor_coev p q hl.1 hr.1, hi.tensor_ev p q hl.2 hr.2⟩

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (C : boundaryOps.FaithfulCarrier) (unitorLaws :
    boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] tensorMap dagger tensor CBU.instCategory

local notation "𝕄" => monoidal symmetricLaws C unitorLaws


private def ScaleOut (f : X ⟶ Y) (x : ℂ) : Prop := f ≫ dagger f = x • 𝟙 X

private def ScaleIn (f : X ⟶ Y) (x : ℂ) : Prop := dagger f ≫ f = x • 𝟙 Y

private theorem scale_comp {f : X ⟶ Y} {g : Y ⟶ W} {x y : ℂ}
    (hf : ScaleOut f x) (hg : ScaleOut g y) : ScaleOut (f ≫ g) (x * y) := by
  unfold ScaleOut at *
  rw [dagger_comp, Category.assoc, ← Category.assoc g, hg, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, hf, smul_smul, mul_comm]

private theorem scale_tensor {f : X ⟶ Y} {x : ℂ} (V : CBU.{w} bordisms partitionFunction traceFolds)
    (h : ScaleOut f x) : ScaleOut (f ⊠ₘ 𝟙 V) x := by
  unfold ScaleOut at *
  rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, h, Category.id_comp,
    tensorMap_smul_left, tensorMap_id]

private theorem tensor_scale {f : X ⟶ Y} {x : ℂ} (V : CBU.{w} bordisms partitionFunction traceFolds)
    (h : ScaleOut f x) : ScaleOut (𝟙 V ⊠ₘ f) x := by
  unfold ScaleOut at *
  rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, h, Category.id_comp,
    tensorMap_smul_right, tensorMap_id]

private theorem scale_hom {e : X ≅ Y} (h : e.inv = dagger e.hom) : ScaleOut e.hom 1 := by
  rw [ScaleOut, ← h, Iso.hom_inv_id, one_smul]

private theorem scale_inv {e : X ≅ Y} (h : e.inv = dagger e.hom) : ScaleOut e.inv 1 := by
  rw [ScaleOut, h, dagger_dagger, ← h, Iso.inv_hom_id, one_smul]

private theorem scaleIn_iff (f : X ⟶ Y) (x : ℂ) : ScaleIn f x ↔ ScaleOut (dagger f) x := by
  rw [ScaleIn, ScaleOut, dagger_dagger]

private theorem scaleIn_comp {f : X ⟶ Y} {g : Y ⟶ W} {x y : ℂ}
    (hf : ScaleIn f x) (hg : ScaleIn g y) : ScaleIn (f ≫ g) (x * y) := by
  rw [scaleIn_iff, dagger_comp, mul_comm]
  exact scale_comp ((scaleIn_iff _ _).mp hg) ((scaleIn_iff _ _).mp hf)

private theorem scaleIn_tensor {f : X ⟶ Y} {x : ℂ} (V : CBU.{w} bordisms partitionFunction traceFolds)
    (h : ScaleIn f x) : ScaleIn (f ⊠ₘ 𝟙 V) x := by
  rw [scaleIn_iff, ← tensorMap_dagger, dagger_id]
  exact scale_tensor symmetricLaws V ((scaleIn_iff _ _).mp h)

private theorem tensor_scaleIn {f : X ⟶ Y} {x : ℂ} (V : CBU.{w} bordisms partitionFunction traceFolds)
    (h : ScaleIn f x) : ScaleIn (𝟙 V ⊠ₘ f) x := by
  rw [scaleIn_iff, ← tensorMap_dagger, dagger_id]
  exact tensor_scale symmetricLaws V ((scaleIn_iff _ _).mp h)

private theorem scaleIn_hom {e : X ≅ Y} (h : e.inv = dagger e.hom) : ScaleIn e.hom 1 := by
  rw [ScaleIn, ← h, Iso.inv_hom_id, one_smul]

private theorem scaleIn_inv {e : X ≅ Y} (h : e.inv = dagger e.hom) : ScaleIn e.inv 1 := by
  rw [ScaleIn, h, dagger_dagger, ← h, Iso.hom_inv_id, one_smul]

private theorem scaleLaws :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    ScaleLaws (K := CBU.{w} bordisms partitionFunction traceFolds) (fun f r => ScaleOut f r) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  exact {
    comp := fun hf hg => scale_comp hf hg
    tensor_id := fun V h => scale_tensor symmetricLaws V h
    id_tensor := fun V h => tensor_scale symmetricLaws V h
    left_hom := fun A => scale_inv (insertL_unitary symmetricLaws unitorLaws A)
    left_inv := fun A => scale_hom (insertL_unitary symmetricLaws unitorLaws A)
    right_hom := fun A => scale_inv (insertR_unitary symmetricLaws unitorLaws A)
    right_inv := fun A => scale_hom (insertR_unitary symmetricLaws unitorLaws A)
    assoc_hom := fun A B V => scale_hom (tensorAssoc_unitary symmetricLaws A B V)
    assoc_inv := fun A B V => scale_inv (tensorAssoc_unitary symmetricLaws A B V) }

private theorem scaleInLaws :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    ScaleLaws (K := CBU.{w} bordisms partitionFunction traceFolds) (fun f r => ScaleIn f r) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  exact {
    comp := fun hf hg => scaleIn_comp hf hg
    tensor_id := fun V h => scaleIn_tensor symmetricLaws V h
    id_tensor := fun V h => tensor_scaleIn symmetricLaws V h
    left_hom := fun A => scaleIn_inv (insertL_unitary symmetricLaws unitorLaws A)
    left_inv := fun A => scaleIn_hom (insertL_unitary symmetricLaws unitorLaws A)
    right_hom := fun A => scaleIn_inv (insertR_unitary symmetricLaws unitorLaws A)
    right_inv := fun A => scaleIn_hom (insertR_unitary symmetricLaws unitorLaws A)
    assoc_hom := fun A B V => scaleIn_hom (tensorAssoc_unitary symmetricLaws A B V)
    assoc_inv := fun A B V => scaleIn_inv (tensorAssoc_unitary symmetricLaws A B V) }

attribute [local semireducible] CBU.instCategory

private theorem pairNorm_iff (p : @ExactPairing _ _ 𝕄 X Y) (r : ℂ) :
    PairNorm symmetricLaws C unitorLaws p r ↔ ScaleOut p.coevaluation' r ∧ ScaleIn p.evaluation' r := Iff.rfl

theorem PairNorm.tensor (p : @ExactPairing _ _ 𝕄 X Y)
    (q : @ExactPairing _ _ 𝕄 X' Y') (r s : ℂ)
    (hp : PairNorm symmetricLaws C unitorLaws p r) (hq : PairNorm symmetricLaws C unitorLaws q s) :
    PairNorm symmetricLaws C unitorLaws (@ExactPairing.tensor _ _ 𝕄 X X' Y Y' p q) (r * s) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  exact scaleNorm_product (K := CBU.{w} bordisms partitionFunction traceFolds) (fun p r =>
    PairNorm symmetricLaws C unitorLaws p r)
    (fun f r => ScaleOut f r) (fun f r => ScaleIn f r)
    (scaleLaws symmetricLaws C unitorLaws) (scaleInLaws symmetricLaws C unitorLaws) (fun v x =>
      pairNorm_iff symmetricLaws C unitorLaws v x)
    p q r s hp hq

end Wormholes.TracePairingData.CBU
