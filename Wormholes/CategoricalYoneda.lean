module

public import Wormholes.CategoricalReconstruction
public import Wormholes.BUYonedaDoubleWStar

/-!
# The normal Yoneda equivalence for a unitary bordism category

The test objects are the original boundaries. Between them take the
double commutant of the regular actions. On this smaller category the
Hilbert presheaves are normal linear dagger functors and their arrows
are uniformly bounded natural transformations.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace Wormholes.TracePairingData.CBU.Overlap

open scoped Wormholes.TracePairingData.CBUvN

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
attribute [local irreducible] pairing solution presentation vNPresentation embedding

/-- The equivalence has normal functors, unitary comparisons and
normal point evaluations. -/
structure YonedaLaws (targetStructure : WStar.Presentation (VnPresheaf.{t} bordisms partitionFunction
    traceFolds))
    (E : CBU.{max v r t} bordisms partitionFunction traceFolds ≌ VnPresheaf.{t} bordisms partitionFunction
      traceFolds) : Prop where
  cStar : CStarCategory (VnPresheaf.{t} bordisms partitionFunction traceFolds)
  wStar : let := cStar
    WStar.WStarCategory (VnPresheaf.{t} bordisms partitionFunction traceFolds)
  complete : WStar.IsCauchyComplete.{max v r t} (VnPresheaf.{t} bordisms partitionFunction traceFolds)
  additive : E.functor.Additive
  inverse_additive : E.inverse.Additive
  linear : E.functor.Linear ℂ
  inverse_linear : E.inverse.Linear ℂ
  dagger : E.functor.PreservesDagger
  inverse_dagger : E.inverse.PreservesDagger
  normal : presentation.Normal targetStructure E.functor
  inverse_normal : targetStructure.Normal presentation E.inverse
  evaluate_normal (X : CBUvN bordisms partitionFunction traceFolds) :
    targetStructure.Normal WStar.Hilbert.presentation
    (WStar.Hilbert.BoundedPresheaf.evaluate vNPresentation X)
  unit_unitary (X) : E.unitIso.inv.app X = TauCeti.dagger (E.unitIso.hom.app X)
  counit_unitary (F) : E.counitIso.inv.app F = TauCeti.dagger (E.counitIso.hom.app F)
  isometry {X Y} (f : X ⟶ Y) : ‖E.functor.map f‖ = ‖f‖
  inverse_isometry {F targetPresheaf} (f : F ⟶ targetPresheaf) : ‖E.inverse.map f‖ = ‖f‖

theorem yonedaLaws (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders₁ :
    bordisms.CylinderSemigroup) :
    YonedaLaws.{t} (vNPresheafPresentation.{t} sectors cylinders₁)
      (vNYonedaEquivalence.{t} sectors cylinders₁) where
  cStar := vN_cStar.{t} sectors cylinders₁
  wStar := vN_wStar.{t} sectors cylinders₁
  complete := vN_presheaf_complete.{t} sectors cylinders₁
  additive := inferInstance
  inverse_additive := inferInstance
  linear := inferInstance
  inverse_linear := inferInstance
  dagger := inferInstance
  inverse_dagger := inferInstance
  normal := vN_normal_forward.{t} sectors cylinders₁
  inverse_normal := vN_normal_inverse.{t} sectors cylinders₁
  evaluate_normal := vN_normal_evaluate.{t} sectors cylinders₁
  unit_unitary := vN_unit_unitary.{t} sectors cylinders₁
  counit_unitary := vN_counit_unitary.{t} sectors cylinders₁
  isometry := vN_norm_forward.{t} sectors cylinders₁
  inverse_isometry := vN_norm_inverse.{t} sectors cylinders₁

end Wormholes.TracePairingData.CBU.Overlap

namespace Wormholes.UnitaryBordism.Cylinders

open Spatial Spatial.Germ.Outward TracePairingData
open scoped TracePairingData.CBU TracePairingData.CBUvN

universe y w u v i j
variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData} (cylinders₂ : unitaryBordisms.Cylinders)
    [TopologicalSpace unitaryBordisms.Closed]
  (ht : cylinders₂.Thermal) (partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection)

local notation "bordismIdentities" => cylinders₂.diagrams ht
local notation "collars" => cylinders₂.toCylinders.collars ht

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000

/-- Original boundaries with their double-commutant homs. -/
abbrev DoubleCommutant :=
  CBUvN unitaryBordisms.bordisms.tracePairingData partitionFunction
    (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds

/-- Normal Hilbert presheaves on the original boundaries. -/
abbrev HilbertPresheaf :=
  CBU.Overlap.VnPresheaf.{y} unitaryBordisms.bordisms.tracePairingData partitionFunction
    (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds

/-- The unitary equivalence of §7.4. The universe of sums contains
the boundaries, the sectors and the target Hilbert spaces. -/
abbrev yonedaEquivalence :
    cylinders₂.BabyUniverse.{max (w+1) u v i y} ht partitionFunction ≌ cylinders₂.HilbertPresheaf.{y} ht
      partitionFunction :=
  CBU.Overlap.vNYonedaEquivalence.{y} ((bordismIdentities).sectors partitionFunction) collars

/-- The preduals on bounded natural transformations. -/
abbrev yonedaPresentation : WStar.Presentation (cylinders₂.HilbertPresheaf.{y} ht partitionFunction) :=
  CBU.Overlap.vNPresheafPresentation.{y} ((bordismIdentities).sectors partitionFunction) collars

/-- Both functors are normal and isometric. The unit and counit are unitary. -/
theorem yoneda :
    CBU.Overlap.YonedaLaws.{y} (cylinders₂.yonedaPresentation.{y} ht partitionFunction)
      (cylinders₂.yonedaEquivalence.{y} ht partitionFunction) :=
  CBU.Overlap.yonedaLaws.{y} ((bordismIdentities).sectors partitionFunction) collars

end Wormholes.UnitaryBordism.Cylinders
