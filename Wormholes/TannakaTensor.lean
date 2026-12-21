module

public import Wormholes.TannakaDiagonal
public import Wormholes.TannakaParity
public import Wormholes.TannakaTransport
public import Wormholes.RepresentationTensor

/-!
# The super tensor product of the lifted representations

The normal extension and the sector realization are naturally unitarily
isomorphic. Transport the sector product through this particular comparison
so it has the diagonal group action and the exchange sign of the central
parity element, even on arbitrary projections of orthogonal sums.
-/

@[expose] public noncomputable section

open CategoryTheory
namespace Wormholes.TracePairingData

open scoped CBU CBUvN

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {spatial : bordisms.SpatialData} {disjointUnion :
    bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {symmetricLaws : boundaryOps.SymmetricLaws} {boundaryGeometry : boundaryOps.BoundaryGeometry}
  {𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction}

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000

namespace CBU.FiberRestriction

variable {sectors : SectorRepresentatives bordisms partitionFunction
  symmetricLaws.toGluingIdentities.presentation.traceFolds}
  {tensorators : symmetricLaws.TensoratorMatrices sectors} (e : FiberRestriction.{h} symmetricLaws
    boundaryGeometry sectors tensorators 𝒵)
  (J : (𝒵.analyticModel symmetricLaws boundaryGeometry).symmetryExtension)
  {X Y V X' Y' : CBU.{h} bordisms partitionFunction symmetricLaws.toGluingIdentities.presentation.traceFolds}

local notation "traceFolds" => symmetricLaws.toGluingIdentities.presentation.traceFolds
set_option quotPrecheck false in
local notation "presentation" => (𝒵.analyticModel symmetricLaws boundaryGeometry).presentation
local notation "𝒵obj" => extendedSpace sectors cylinders
local notation "u₀" => e.comparison presentation J
local notation "π₀" => extendedPair symmetricLaws sectors tensorators
local notation "fermionGrading" => extendedGrade symmetricLaws boundaryGeometry sectors
local infixr:70 " ⊠ " => CBU.tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
set_option quotPrecheck false in
local notation "Γ" => (𝒵.analyticModel symmetricLaws boundaryGeometry).Aut
local notation "ρ" => Realization.completedAction J
set_option quotPrecheck false in
local notation "z₀" => (𝒵.analyticModel symmetricLaws boundaryGeometry).gradedTensor.paritySymmetry
local notation "𝕀" => tensorUnit spatial partitionFunction traceFolds

attribute [local irreducible] CBU.tensor tensorMap tensorAssoc tensorSwap insertL insertR extendedUnitaryAtEmpty
  extendedMap extendedPair extendedGrade comparison action

/-- The product on the underlying Hilbert spaces of the lifted representations. -/
def repPair (X Y : CBU.{h} bordisms partitionFunction traceFolds) :
    HilbertPair (J.functor.obj X) (J.functor.obj Y) (J.functor.obj (X ⊠ Y)) :=
  (π₀ X Y).transport (u₀ X).symm (u₀ Y).symm (u₀ (X ⊠ Y))

local notation "π₁" => e.repPair J

theorem repPair_comparison (x : 𝒵obj X) (y : 𝒵obj Y) :
    (π₁ X Y).pure (u₀ X x) (u₀ Y y) = u₀ (X ⊠ Y) ((π₀ X Y).pure x y) := by
  rw [repPair, HilbertPair.transport_pure, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

attribute [local irreducible] repPair

theorem repPair_diagonal (g : Γ) (x : J.functor.obj X) (y : J.functor.obj Y) :
    ρ (X ⊠ Y) g ((π₁ X Y).pure x y) = (π₁ X Y).pure (ρ X g x) (ρ Y g y) := by
  obtain ⟨x,rfl⟩ := (u₀ X).surjective x
  obtain ⟨y,rfl⟩ := (u₀ Y).surjective y
  erw [e.repPair_comparison, ← e.comparison_action, e.action_pair,
    ← e.comparison_action, ← e.comparison_action, e.repPair_comparison]

theorem repPair_natural (f : X ⟶ X') (g : Y ⟶ Y') (x : J.functor.obj X) (y : J.functor.obj Y) :
    J.functor.map (f ⊠ₘ g) ((π₁ X Y).pure x y) =
      (π₁ X' Y').pure (J.functor.map f x) (J.functor.map g y) := by
  obtain ⟨x,rfl⟩ := (u₀ X).surjective x
  obtain ⟨y,rfl⟩ := (u₀ Y).surjective y
  erw [e.repPair_comparison, ← e.comparison_natural presentation J, extendedPair_natural,
    ← e.comparison_natural presentation J, ← e.comparison_natural presentation J, e.repPair_comparison]

theorem comparison_homogeneous {p : Bool} {x : 𝒵obj X}
    (hx : ρ X z₀ (u₀ X x) = if p then -(u₀ X x) else u₀ X x) :
    (fermionGrading X).Homogeneous p x := by
  apply (u₀ X).injective
  erw [e.comparison_parity, hx]
  cases p <;> simp

/-- Identification of the tensor unit with the trivial representation. -/
def repUnit : ℂ ≃ₗᵢ[ℂ] J.functor.obj 𝕀 :=
  (extendedUnitaryAtEmpty.{h} sectors cylinders spatial).symm.trans (u₀ 𝕀)

theorem repUnit_trivial (g : Γ) : ρ 𝕀 g (e.repUnit J 1) = e.repUnit J 1 :=
  (e.comparison_action J (X := 𝕀) g ((extendedUnitaryAtEmpty.{h} sectors cylinders spatial).symm 1)).symm.trans
    (congrArg (u₀ 𝕀) (e.action_fixes_one J g))

variable (hT : ExtendedCoherence.{h} symmetricLaws boundaryGeometry sectors tensorators)
include hT

theorem repPair_left (x : J.functor.obj X) :
    J.functor.map (insertL symmetricLaws boundaryGeometry.unitorLaws X).hom x =
      (π₁ 𝕀 X).pure (e.repUnit J 1) x := by
  obtain ⟨x,rfl⟩ := (u₀ X).surjective x
  exact (e.comparison_natural presentation J (insertL symmetricLaws boundaryGeometry.unitorLaws X).hom x).symm.trans
    ((congrArg (u₀ (𝕀 ⊠ X)) (hT.left X x)).trans
      (e.repPair_comparison J (X := 𝕀) (Y := X) _ x).symm)

theorem repPair_right (x : J.functor.obj X) :
    J.functor.map (insertR symmetricLaws boundaryGeometry.unitorLaws X).hom x =
      (π₁ X 𝕀).pure x (e.repUnit J 1) := by
  obtain ⟨x,rfl⟩ := (u₀ X).surjective x
  exact (e.comparison_natural presentation J (insertR symmetricLaws boundaryGeometry.unitorLaws X).hom x).symm.trans
    ((congrArg (u₀ (X ⊠ 𝕀)) (hT.right X x)).trans
      (e.repPair_comparison J (X := X) (Y := 𝕀) x _).symm)

theorem repPair_assoc (x : J.functor.obj X) (y : J.functor.obj Y) (v : J.functor.obj V) :
    J.functor.map (tensorAssoc symmetricLaws X Y V).hom ((π₁ (X ⊠ Y) V).pure ((π₁ X Y).pure x y) v) =
      (π₁ X (Y ⊠ V)).pure x ((π₁ Y V).pure y v) := by
  obtain ⟨x,rfl⟩ := (u₀ X).surjective x
  obtain ⟨y,rfl⟩ := (u₀ Y).surjective y
  obtain ⟨v,rfl⟩ := (u₀ V).surjective v
  erw [e.repPair_comparison J x y, e.repPair_comparison J y v,
    e.repPair_comparison J ((π₀ X Y).pure x y) v, e.repPair_comparison J x ((π₀ Y V).pure y v),
    ← e.comparison_natural presentation J, hT.assoc]

theorem repPair_swap (p q : Bool) (x : J.functor.obj X) (y : J.functor.obj Y)
    (hx : ρ X z₀ x = if p then -x else x) (hy : ρ Y z₀ y = if q then -y else y) :
    J.functor.map (tensorSwap symmetricLaws X Y).hom ((π₁ X Y).pure x y) =
      (if p && q then (-1 : ℂ) else 1) • (π₁ Y X).pure y x := by
  obtain ⟨x,rfl⟩ := (u₀ X).surjective x
  obtain ⟨y,rfl⟩ := (u₀ Y).surjective y
  erw [e.repPair_comparison, e.repPair_comparison, ← e.comparison_natural presentation J,
    hT.swap X Y p q x y (e.comparison_homogeneous J hx) (e.comparison_homogeneous J hy),
    map_smul]

omit hT

/-- The tensor comparison for the normal equivalence, with the same
distinguished central element as the boundary theory. -/
def representationTensor (hT : ExtendedCoherence.{h} symmetricLaws boundaryGeometry sectors tensorators) :
    letI : MonoidalCategory (CBU.{h} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    letI : SymmetricCategory (CBU.{h} bordisms partitionFunction traceFolds) :=
      symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    RepresentationTensor (Realization.repEquivalence J).functor z₀
      (𝒵.analyticModel symmetricLaws boundaryGeometry).gradedTensor.paritySymmetry_mul_self := by
  letI : MonoidalCategory (CBU.{h} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI : SymmetricCategory (CBU.{h} bordisms partitionFunction traceFolds) :=
    symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  exact {
    central := (𝒵.analyticModel symmetricLaws boundaryGeometry).gradedTensor.paritySymmetry_central
    unit := e.repUnit J
    pair := π₁
    trivial := e.repUnit_trivial J
    diagonal := fun _ _ => e.repPair_diagonal J
    natural := fun f g => e.repPair_natural J f g
    left := fun _ => e.repPair_left J hT
    right := fun _ => e.repPair_right J hT
    assoc := fun _ _ _ => e.repPair_assoc J hT
    swap := fun _ _ => e.repPair_swap J hT }

end CBU.FiberRestriction
end Wormholes.TracePairingData
