module

public import Wormholes.BUOrderedTensorMatch

/-!
# Associativity and symmetry of ordered conjugation on finite objects

Project the coherence diagrams for the ordered conjugation functor to
the ambient category. Agreement of the tensor maps then gives the
diagrams for the geometric comparison on finite objects.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 30000
set_option synthInstance.maxHeartbeats 80000

section

open Functor.LaxMonoidal

variable {K : Type*} [Category* K] [MonoidalCategory K] {J : ObjectProperty K} [J.IsMonoidal]
  (T : J.FullSubcategory ⥤ J.FullSubcategory)

/-- Keep the five arrows separate while identifying their underlying objects. -/
private def AssocAt {A B C D E F rightAssociated : K}
    (xy : A ⊗ B ⟶ D) (xyv : D ⊗ C ⟶ F) (yv : B ⊗ C ⟶ E) (xyv' : A ⊗ E ⟶ rightAssociated) (a : F ⟶ rightAssociated) :
    Prop :=
  (xy ⊗ₘ 𝟙 C) ≫ xyv ≫ a = (α_ A B C).hom ≫ (𝟙 A ⊗ₘ yv) ≫ xyv'

private theorem assocAt_eq {A B C D E F rightAssociated : K}
    (xy : A ⊗ B ⟶ D) (xyv : D ⊗ C ⟶ F) (yv : B ⊗ C ⟶ E) (xyv' : A ⊗ E ⟶ rightAssociated) (a : F ⟶ rightAssociated)
    (h : AssocAt xy xyv yv xyv' a)
    {l : (A ⊗ B) ⊗ C ⟶ D ⊗ C} {r : A ⊗ B ⊗ C ⟶ A ⊗ E}
    {s : (A ⊗ B) ⊗ C ⟶ A ⊗ B ⊗ C}
    (hl : xy ⊗ₘ 𝟙 C = l) (hr : 𝟙 A ⊗ₘ yv = r) (hs : (α_ A B C).hom = s) :
    l ≫ xyv ≫ a = s ≫ r ≫ xyv' := by
  subst l r s
  exact h

private theorem underlying_assoc [T.Monoidal] (X Y V : J.FullSubcategory)
    {xy : (T.obj X).obj ⊗ (T.obj Y).obj ⟶ (T.obj (X ⊗ Y)).obj}
    {xyv : (T.obj (X ⊗ Y)).obj ⊗ (T.obj V).obj ⟶ (T.obj ((X ⊗ Y) ⊗ V)).obj}
    {yv : (T.obj Y).obj ⊗ (T.obj V).obj ⟶ (T.obj (Y ⊗ V)).obj}
    {xyv' : (T.obj X).obj ⊗ (T.obj (Y ⊗ V)).obj ⟶ (T.obj (X ⊗ Y ⊗ V)).obj}
    (hxy : (μ T X Y).hom = xy) (hxyv : (μ T (X ⊗ Y) V).hom = xyv)
    (hyv : (μ T Y V).hom = yv) (hxyv' : (μ T X (Y ⊗ V)).hom = xyv')
    {a : (T.obj ((X ⊗ Y) ⊗ V)).obj ⟶ (T.obj (X ⊗ Y ⊗ V)).obj}
    (ha : (T.map (α_ X Y V).hom).hom = a) :
    AssocAt xy xyv yv xyv' a := by
  subst xy yv xyv xyv' a
  have h := associativity T X Y V
  rw [← tensorHom_id, ← id_tensorHom] at h
  exact congrArg (fun f => f.hom) h

private theorem underlying_swap [SymmetricCategory K] [T.Braided]
    (X Y : J.FullSubcategory)
    {xy : (T.obj X).obj ⊗ (T.obj Y).obj ⟶ (T.obj (X ⊗ Y)).obj}
    {yx : (T.obj Y).obj ⊗ (T.obj X).obj ⟶ (T.obj (Y ⊗ X)).obj}
    (hxy : (μ T X Y).hom = xy) (hyx : (μ T Y X).hom = yx)
    {s : (T.obj (X ⊗ Y)).obj ⟶ (T.obj (Y ⊗ X)).obj}
    (hs : (T.map (β_ X Y).hom).hom = s) :
    xy ≫ s = (β_ (T.obj X).obj (T.obj Y).obj).hom ≫ yx := by
  subst xy yx s
  exact congrArg (fun f => f.hom) (Functor.LaxBraided.braided (F := T) X Y)

end

universe w

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B)) (kets.bar (disjointUnion.obj A B)))
  (hμ : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (μ B V) (boundaryOps.pre (μ A C) (disjointUnion.pair (symmetricLaws.glue.conj f)
      (symmetricLaws.glue.conj g))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local notation "Φ" => barTensorIso symmetricLaws boundaryGeometry.unitorLaws μ hμ
local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws

attribute [local irreducible] tensorMap dagger tensor barObject CBU.instCategory barMap
  SectorResolution.rightPairing SectorResolution.leftPairing barTensorIso tensorAssoc tensorSwap

private theorem assocAt_raw {A B C L M N O : CBU.{w} bordisms partitionFunction traceFolds}
    (xy : A ⊠ B ⟶ L) (xyv : L ⊠ C ⟶ N) (yv : B ⊠ C ⟶ M) (xyv' : A ⊠ M ⟶ O) (a : N ⟶ O)
    (h : letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
         AssocAt (A := A) (B := B) (C := C) xy xyv yv xyv' a) :
    (xy ⊠ₘ 𝟙 C) ≫ xyv ≫ a = (tensorAssoc symmetricLaws A B C).hom ≫ (𝟙 A ⊠ₘ yv) ≫ xyv' := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  exact assocAt_eq (A := A) (B := B) (C := C) xy xyv yv xyv' a h rfl rfl rfl

private theorem finiteAssocAt {X Y V : CBU.{w} bordisms partitionFunction traceFolds}
    (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
      (hv : IsFiniteDimensional cylinders V)
    (hcmp : ∀ A B : CBUfd.{w} cylinders partitionFunction traceFolds,
      letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
        finiteMonoidal symmetricLaws boundaryGeometry
      letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
        partitionFunction) (traceFolds := traceFolds)
      (Functor.LaxMonoidal.μ (finiteOrderedBar symmetricLaws boundaryGeometry) A B).hom = (Φ A.obj B.obj).hom) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    AssocAt (A := conjugateObj X) (B := conjugateObj Y) (C := conjugateObj V) (Φ X Y).hom (Φ (X ⊠ Y) V).hom
      (Φ Y V).hom (Φ X (Y ⊠ V)).hom (conjugateMap (tensorAssoc symmetricLaws X Y V).hom) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let A : CBUfd.{w} cylinders partitionFunction traceFolds := ⟨X, hx⟩
  let B : CBUfd.{w} cylinders partitionFunction traceFolds := ⟨Y, hy⟩
  let C : CBUfd.{w} cylinders partitionFunction traceFolds := ⟨V, hv⟩
  let T := finiteOrderedBar.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  exact underlying_assoc T A B C (hcmp A B) (hcmp (A ⊗ B) C) (hcmp B C) (hcmp A (B ⊗ C))
    (finiteOrderedBar_map symmetricLaws boundaryGeometry (α_ A B C).hom)

/-- Associativity of the ordered geometric tensor comparison on finite objects. -/
theorem finite_bar_assoc_raw {X Y V : CBU.{w} bordisms partitionFunction traceFolds}
    (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
      (hv : IsFiniteDimensional cylinders V)
    (hcmp : ∀ A B : CBUfd.{w} cylinders partitionFunction traceFolds,
      letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
        finiteMonoidal symmetricLaws boundaryGeometry
      letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
        partitionFunction) (traceFolds := traceFolds)
      (Functor.LaxMonoidal.μ (finiteOrderedBar symmetricLaws boundaryGeometry) A B).hom = (Φ A.obj B.obj).hom) :
    ((Φ X Y).hom ⊠ₘ 𝟙 (conjugateObj V)) ≫ (Φ (X ⊠ Y) V).hom ≫ conjugateMap (tensorAssoc symmetricLaws X Y
      V).hom =
      (tensorAssoc symmetricLaws (conjugateObj X) (conjugateObj Y) (conjugateObj V)).hom ≫
        (𝟙 (conjugateObj X) ⊠ₘ (Φ Y V).hom) ≫
        (Φ X (Y ⊠ V)).hom := by
  exact assocAt_raw symmetricLaws boundaryGeometry (Φ X Y).hom (Φ (X ⊠ Y) V).hom
    (Φ Y V).hom (Φ X (Y ⊠ V)).hom (conjugateMap (tensorAssoc symmetricLaws X Y V).hom)
    (finiteAssocAt symmetricLaws boundaryGeometry μ hμ hx hy hv hcmp)

/-- The geometric tensor comparison commutes with exchange on finite objects. -/
theorem finite_bar_swap_raw {X Y : CBU.{w} bordisms partitionFunction traceFolds}
    (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
    (hcmp : ∀ A B : CBUfd.{w} cylinders partitionFunction traceFolds,
      letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
        finiteMonoidal symmetricLaws boundaryGeometry
      letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
        partitionFunction) (traceFolds := traceFolds)
      (Functor.LaxMonoidal.μ (finiteOrderedBar symmetricLaws boundaryGeometry) A B).hom = (Φ A.obj B.obj).hom) :
    (Φ X Y).hom ≫ conjugateMap (tensorSwap symmetricLaws X Y).hom =
      (tensorSwap symmetricLaws (conjugateObj X) (conjugateObj Y)).hom ≫ (Φ Y X).hom := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := symmetric.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (partitionFunction := partitionFunction) (traceFolds := traceFolds)
  let _ := finiteOrderedBarBraided.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let A : CBUfd.{w} cylinders partitionFunction traceFolds := ⟨X, hx⟩
  let B : CBUfd.{w} cylinders partitionFunction traceFolds := ⟨Y, hy⟩
  let T := finiteOrderedBar.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  exact underlying_swap T A B (hcmp A B) (hcmp B A) (finiteOrderedBar_map symmetricLaws boundaryGeometry
    (β_ A B).hom)

end Wormholes.TracePairingData.CBU
