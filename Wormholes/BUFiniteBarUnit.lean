module

public import Wormholes.BUFiniteDoublePath
public import Wormholes.BUUnitaryUnitDual

/-!
# The unit map for conjugation

The monoidal unit is finite. Its comparison with its conjugate comes
from the ordered conjugation functor on the finite part. The finite
unit laws descend along the full inclusion, as does the unit equation
for the geometric double identification.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 28000
set_option synthInstance.maxHeartbeats 80000

section

open Functor.LaxMonoidal MonoidalOpposite

private theorem ordered_unit {K : Type*} [Category* K] [MonoidalCategory K]
    [RightRigidCategory K] [SymmetricCategory K]
    {d : ∀ {A B : K}, (A ⟶ B) → (B ⟶ A)} (L : MonoidalDaggerLaws d) :
    letI := L.reversedMonoidal
    ε (L.reversed ⋙ unmopFunctor K) = (MonoidalDaggerLaws.chosenUnit K).inv := by
  let _ := L.reversedMonoidal
  exact Category.id_comp (MonoidalDaggerLaws.chosenUnit K).inv

private theorem ordered_unitary {K : Type*} [Category* K] [MonoidalCategory K]
    [RightRigidCategory K] [SymmetricCategory K]
    {d : ∀ {A B : K}, (A ⟶ B) → (B ⟶ A)} (L : MonoidalDaggerLaws d)
    (hu : (MonoidalDaggerLaws.chosenUnit K).inv = d (MonoidalDaggerLaws.chosenUnit K).hom) :
    letI := L.reversedMonoidal
    let e := Functor.Monoidal.εIso (L.reversed ⋙ unmopFunctor K)
    e.inv = d e.hom := by
  let _ := L.reversedMonoidal
  have he : Functor.Monoidal.εIso (L.reversed ⋙ unmopFunctor K) =
      (MonoidalDaggerLaws.chosenUnit K).symm := Iso.ext (ordered_unit L)
  change (Functor.Monoidal.εIso (L.reversed ⋙ unmopFunctor K)).inv =
    d (Functor.Monoidal.εIso (L.reversed ⋙ unmopFunctor K)).hom
  rw [he]
  change (MonoidalDaggerLaws.chosenUnit K).hom = d (MonoidalDaggerLaws.chosenUnit K).inv
  rw [hu, L.invol]

variable {K : Type*} [Category* K] [MonoidalCategory K]
  {J : ObjectProperty K} [J.IsMonoidal] (B : J.FullSubcategory ⥤ J.FullSubcategory)
  [B.Monoidal]

private theorem underlying_left (X : J.FullSubcategory)
    {a : 𝟙_ K ⟶ (B.obj (𝟙_ J.FullSubcategory)).obj}
    {m : (B.obj (𝟙_ J.FullSubcategory)).obj ⊗ (B.obj X).obj ⟶
      (B.obj ((𝟙_ J.FullSubcategory) ⊗ X)).obj}
    {b : (B.obj ((𝟙_ J.FullSubcategory) ⊗ X)).obj ⟶ (B.obj X).obj}
    {l : (𝟙_ K) ⊗ (B.obj X).obj ⟶ (B.obj X).obj}
    (ha : (ε B).hom = a) (hm : (μ B (𝟙_ J.FullSubcategory) X).hom = m)
    (hb : (B.map (λ_ X).hom).hom = b) (hl : (λ_ (B.obj X)).hom.hom = l) :
    l = (a ⊗ₘ 𝟙 _) ≫ m ≫ b := by
  subst a m b l
  have h := left_unitality B X
  rw [← tensorHom_id] at h
  exact congrArg (fun f => f.hom) h

private theorem underlying_right (X : J.FullSubcategory)
    {a : 𝟙_ K ⟶ (B.obj (𝟙_ J.FullSubcategory)).obj}
    {m : (B.obj X).obj ⊗ (B.obj (𝟙_ J.FullSubcategory)).obj ⟶
      (B.obj (X ⊗ (𝟙_ J.FullSubcategory))).obj}
    {b : (B.obj (X ⊗ (𝟙_ J.FullSubcategory))).obj ⟶ (B.obj X).obj}
    {r : (B.obj X).obj ⊗ (𝟙_ K) ⟶ (B.obj X).obj}
    (ha : (ε B).hom = a) (hm : (μ B X (𝟙_ J.FullSubcategory)).hom = m)
    (hb : (B.map (ρ_ X).hom).hom = b) (hr : (ρ_ (B.obj X)).hom.hom = r) :
    r = (𝟙 _ ⊗ₘ a) ≫ m ≫ b := by
  subst a m b r
  have h := right_unitality B X
  rw [← id_tensorHom] at h
  exact congrArg (fun f => f.hom) h

private theorem underlying_unit_square
    (j : 𝟙_ J.FullSubcategory ⟶ B.obj (B.obj (𝟙_ J.FullSubcategory)))
    (ht : j = ε (B ⋙ B))
    {a : 𝟙_ K ⟶ (B.obj (𝟙_ J.FullSubcategory)).obj}
    {b : (B.obj (𝟙_ J.FullSubcategory)).obj ⟶ (B.obj (B.obj (𝟙_ J.FullSubcategory))).obj}
    {c : 𝟙_ K ⟶ (B.obj (B.obj (𝟙_ J.FullSubcategory))).obj}
    (ha : (ε B).hom = a) (hb : (B.map (ε B)).hom = b) (hc : j.hom = c) :
    c = a ≫ b := by
  subst a b c
  exact congrArg (fun f => f.hom) ht

end

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

attribute [local irreducible] tensorMap dagger tensor barObject CBU.instCategory barMap
  SectorResolution.rightPairing SectorResolution.leftPairing barTensorIso geometricBarComponent

local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "𝕀" => tensorUnit spatial partitionFunction traceFolds
local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws

/-- Forget the finiteness witnesses on the unit comparison of ordered conjugation. -/
def barUnitIso : tensorUnit.{w} spatial partitionFunction traceFolds ≅ conjugateObj 𝕀 := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  exact (finiteObjects cylinders).ι.mapIso (Functor.Monoidal.εIso (finiteOrderedBar symmetricLaws
    boundaryGeometry))

theorem barUnitIso_hom :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)
    (barUnitIso.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds).hom =
      (Functor.LaxMonoidal.ε (finiteOrderedBar.{w} symmetricLaws boundaryGeometry (partitionFunction :=
        partitionFunction) (traceFolds := traceFolds))).hom := rfl

theorem barUnitIso_unitary :
    (barUnitIso.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds).inv =
      dagger (barUnitIso symmetricLaws boundaryGeometry partitionFunction traceFolds).hom := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let _ := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  have h := ordered_unitary (finiteMonoidalDagger.{w} symmetricLaws boundaryGeometry (partitionFunction :=
    partitionFunction) (traceFolds := traceFolds))
    (ObjectProperty.hom_ext _ (finite_rightUnitIso_unitary symmetricLaws boundaryGeometry partitionFunction
      traceFolds))
  exact congrArg (fun f => f.hom) h

theorem geometricBarComponent_unit :
    geometricBarComponent.{w} symmetricLaws boundaryGeometry.unitorLaws 𝕀 =
      (barUnitIso symmetricLaws boundaryGeometry partitionFunction traceFolds).hom ≫
        conjugateMap (barUnitIso symmetricLaws boundaryGeometry partitionFunction traceFolds).hom := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let T := finiteOrderedBar.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let I := 𝟙_ (CBUfd.{w} cylinders partitionFunction traceFolds)
  have ha := (barUnitIso_hom.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds).symm
  have hb := (finiteOrderedBar_map symmetricLaws boundaryGeometry (Functor.LaxMonoidal.ε T)).trans
    (congrArg (barMap symmetricLaws boundaryGeometry.unitorLaws) ha)
  exact underlying_unit_square T (daggerPivotal symmetricLaws boundaryGeometry I).hom (daggerPivotal_unit
    symmetricLaws boundaryGeometry partitionFunction traceFolds)
    ha hb (daggerPivotal_geometric symmetricLaws boundaryGeometry I)

variable {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B)) (kets.bar (disjointUnion.obj A B)))
  (hμ : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (μ B V) (boundaryOps.pre (μ A C) (disjointUnion.pair (symmetricLaws.glue.conj f)
      (symmetricLaws.glue.conj g))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))
  {X : CBU.{w} bordisms partitionFunction traceFolds} (hx : IsFiniteDimensional cylinders X)
  (hcmp : ∀ A B : CBUfd.{w} cylinders partitionFunction traceFolds,
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)
    (Functor.LaxMonoidal.μ (finiteOrderedBar symmetricLaws boundaryGeometry) A B).hom =
      (barTensorIso symmetricLaws boundaryGeometry.unitorLaws μ hμ A.obj B.obj).hom)

local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local notation "Φ" => barTensorIso symmetricLaws boundaryGeometry.unitorLaws μ hμ

private theorem left_under (A : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    (λ_ A).hom.hom = (insertL symmetricLaws boundaryGeometry.unitorLaws A.obj).inv := rfl

private theorem right_under (A : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    (ρ_ A).hom.hom = (insertR symmetricLaws boundaryGeometry.unitorLaws A.obj).inv := rfl

include hx hcmp in
theorem finite_bar_left_raw :
    (insertL symmetricLaws boundaryGeometry.unitorLaws (conjugateObj X)).inv =
      ((barUnitIso symmetricLaws boundaryGeometry partitionFunction traceFolds).hom ⊠ₘ 𝟙 (conjugateObj X)) ≫
        (Φ (tensorUnit spatial partitionFunction traceFolds) X).hom ≫
        conjugateMap (insertL symmetricLaws boundaryGeometry.unitorLaws X).inv := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let A : CBUfd.{w} cylinders partitionFunction traceFolds := ⟨X, hx⟩
  let T := finiteOrderedBar.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  have hb := (finiteOrderedBar_map symmetricLaws boundaryGeometry (λ_ A).hom).trans
    (congrArg (barMap symmetricLaws boundaryGeometry.unitorLaws) (left_under symmetricLaws boundaryGeometry A))
  exact underlying_left T A (barUnitIso_hom symmetricLaws boundaryGeometry partitionFunction traceFolds).symm
    (hcmp (𝟙_ _) A) hb
    (left_under symmetricLaws boundaryGeometry (T.obj A))

include hx hcmp in
theorem finite_bar_right_raw :
    (insertR symmetricLaws boundaryGeometry.unitorLaws (conjugateObj X)).inv =
      (𝟙 (conjugateObj X) ⊠ₘ (barUnitIso symmetricLaws boundaryGeometry partitionFunction traceFolds).hom) ≫
        (Φ X (tensorUnit spatial partitionFunction traceFolds)).hom ≫
        conjugateMap (insertR symmetricLaws boundaryGeometry.unitorLaws X).inv := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let A : CBUfd.{w} cylinders partitionFunction traceFolds := ⟨X, hx⟩
  let T := finiteOrderedBar.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  have hb := (finiteOrderedBar_map symmetricLaws boundaryGeometry (ρ_ A).hom).trans
    (congrArg (barMap symmetricLaws boundaryGeometry.unitorLaws) (right_under symmetricLaws boundaryGeometry A))
  exact underlying_right T A (barUnitIso_hom symmetricLaws boundaryGeometry partitionFunction traceFolds).symm
    (hcmp A (𝟙_ _)) hb
    (right_under symmetricLaws boundaryGeometry (T.obj A))

end Wormholes.TracePairingData.CBU
