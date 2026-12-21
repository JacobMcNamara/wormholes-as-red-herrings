module

public import Wormholes.BordismStatistics
public import Wormholes.BordismAntiunitaryTensor
public import Wormholes.QFTSymmetryComparison
public import Wormholes.KoszulQFT
public import Wormholes.RelabeledLimit

/-!
# The antiunitary 𝒯̂ of (4.11) and the group G of Theorem 1.1(c)

`CanonicalLaws` describes the antiunitary determined by the
expansion (5.13) of |TFD_β⟩ at any one β > 0. In particular 𝒯̂_{B̄} 𝒯̂_B = 1.
The formula for 𝓡̂ 𝒯̂_B is conditional on a unitary isomorphism
𝓡 : B̄ ⟶ B. Its existence is never assumed. See footnote 27.

To test membership in G, it suffices for a family of unitaries
to preserve 1 at ∅ and tensor products and to commute with
the operators of all bordisms. Compatibility with unitary
isomorphisms, fermion parity and 𝒯̂ then follows.
-/

@[expose] public noncomputable section

namespace Wormholes

open CategoryTheory Spatial Spatial.Germ.Outward
universe y z w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B X Y : Boundary.{w} Component}

local notation "emptyBoundary" => Boundary.empty Component
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "θ" => Boundary.twist hermitianData.twistIso

namespace UnitaryBordism

variable (unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData)

namespace Cylinders

open TracePairingData
variable {unitaryBordisms} (cylinders : unitaryBordisms.Cylinders) [TopologicalSpace unitaryBordisms.Closed]
  (ht : cylinders.Thermal)
  (partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection)

local notation "bordismIdentities" => cylinders.diagrams ht

variable {cylinders ht partitionFunction}

variable (𝒵₁ : cylinders.Theory.{y} ht partitionFunction)

local notation "ℋ̃" => 𝒵₁.evolution.stateSpace
local notation "𝒯̂" => 𝒯 𝒵₁

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 70000


/-- The symmetries under which every source in 𝓧 is neutral (§9.3.3).
The unitaries preserve 1 at ∅, commute with every bordism operator
and factorize on disjoint unions. -/
structure SymmetryWithNeutralSources (a : ∀ A, ℋ̃ A ≃ₗᵢ[ℂ] ℋ̃ A) : Prop where
  preservesUnit : a (emptyBoundary) 𝒵₁.evolution.one = 𝒵₁.evolution.one
  bordism : ∀ A B (f : BordismIsoClass boundaryFunctor hermitianData A B) x, a B (𝒵₁.evolution.op f x) =
    𝒵₁.evolution.op f (a A x)
  tensor : ∀ A B x y, a (A.sum B) (𝒵₁.pure A B x y) = 𝒵₁.pure A B (a A x) (a B y)

variable {𝒵₁}

def SymmetryWithNeutralSources.iso {a : ∀ A, ℋ̃ A ≃ₗᵢ[ℂ] ℋ̃ A} (h : SymmetryWithNeutralSources 𝒵₁ a) :
    𝒵₁.Iso 𝒵₁ := by
  let e : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₁.evolution := ⟨a,h.preservesUnit,h.bordism⟩
  refine ⟨a,h.preservesUnit,h.bordism,fun _ _ v x =>
    FunctorialQFT.comparison_map (𝒵₁ := 𝒵₁) (𝒵₂ := 𝒵₁) e v x,?_,h.tensor⟩
  intro A x
  change a A ((𝒵₁.grade A).parity x) = (𝒵₁.grade A).parity (a A x)
  erw [← (canonical 𝒵₁).spin_statistics A x,← (canonical 𝒵₁).spin_statistics A (a A x)]
  exact FunctorialQFT.comparison_map (𝒵₁ := 𝒵₁) (𝒵₂ := 𝒵₁) e (θ A) x

variable (𝒵₁)

/-- Exact maximality, including all components of the action. -/
theorem symmetryWithNeutralSources_iff (a : ∀ A, ℋ̃ A ≃ₗᵢ[ℂ] ℋ̃ A) :
    SymmetryWithNeutralSources 𝒵₁ a ↔ ∃! g : 𝒵₁.Aut, ∀ A x, 𝒵₁.action A g x = a A x := by
  constructor
  · intro h
    refine ⟨𝒵₁.autIso.symm h.iso,fun _ _ => rfl,?_⟩
    intro g hg
    apply Subtype.ext
    exact funext fun A => LinearIsometryEquiv.ext (hg A)
  · rintro ⟨g,hg,-⟩
    have e : a = (𝒵₁.autIso g).val :=
      funext fun A => LinearIsometryEquiv.ext fun x => (hg A x).symm
    rw [e]
    exact ⟨(𝒵₁.autIso g).property.preservesUnit,(𝒵₁.autIso g).property.natural,
      (𝒵₁.autIso g).property.tensor⟩

theorem iso_𝒯 (𝒵₂ : cylinders.Theory.{z} ht partitionFunction) (e : 𝒵₁.Iso 𝒵₂)
    (A : Boundary.{w} Component) (x : ℋ̃ A) :
    e.val (conjugateBoundary A) (𝒯̂ A x) = 𝒯 𝒵₂ A (e.val A x) :=
  (bordismIdentities).iso_𝒯 𝒵₁ 𝒵₂ e A x

theorem action_𝒯 (g : 𝒵₁.Aut) (A : Boundary.{w} Component) (x : ℋ̃ A) :
    𝒵₁.action (conjugateBoundary A) g (𝒯̂ A x) = 𝒯̂ A (𝒵₁.action A g x) :=
  iso_𝒯 𝒵₁ 𝒵₁ (𝒵₁.autIso g) A x

/-- Use B̄̄ = B to write 𝒯̂_{B̄} 𝒯̂_B = 1 as an equality in ℋ̃_B. -/
theorem 𝒯_square_eq_id (A : Boundary.{w} Component) (x : ℋ̃ A) :
    cast (congrArg ℋ̃ (hermitianData.bar_sq_at rfl A).symm) (𝒯̂ (conjugateBoundary A) (𝒯̂ A x)) = x :=
  eq_of_heq ((cast_heq _ _).trans ((canonical 𝒵₁).square A x))

/-- Spin–statistics, the Koszul symmetry and the properties of
the antiunitary 𝒯̂ determined by (5.13) at any one β > 0. -/
structure CanonicalLaws : Prop extends Canonical 𝒵₁ where
  koszul : ∀ A B, (𝒵₁.tensor A B).trans (𝒵₁.map (Boundary.swap A B)) =
    (HilbertTensor.koszul (𝒵₁.grade A) (𝒵₁.grade B)).trans (𝒵₁.tensor B A)
  /-- The universal identity 𝒯̂_{B̄} 𝒯̂_B = 1, using B̄̄ = B. -/
  square_eq_id : ∀ A (x : ℋ̃ A),
    cast (congrArg ℋ̃ (hermitianData.bar_sq_at rfl A).symm) (𝒯̂ (conjugateBoundary A) (𝒯̂ A x)) = x
  natural_iso : ∀ {A B} (u : A ⟶ B) x,
    𝒯̂ B (𝒵₁.map u x) = 𝒵₁.map ((Boundary.map hermitianData.bar).map u) (𝒯̂ A x)
  even : ∀ A x, 𝒯̂ A ((𝒵₁.grade A).parity x) = (𝒵₁.grade (conjugateBoundary A)).parity (𝒯̂ A x)
  antiunitary_one : 𝒯̂ (emptyBoundary) 𝒵₁.evolution.one = 𝒵₁.map (eqToHom (Boundary.map_empty
    hermitianData.bar).symm) 𝒵₁.evolution.one
  tensor : ∀ A B (p q : Bool) x y,
    (𝒵₁.grade A).Homogeneous p x → (𝒵₁.grade B).Homogeneous q y →
    𝒯̂ (A.sum B) (𝒵₁.pure A B x y) = (if p && q then (-1 : ℂ) else 1) •
      𝒵₁.map (eqToHom (Boundary.map_sum hermitianData.bar A B).symm)
        (𝒵₁.pure (conjugateBoundary A) (conjugateBoundary B) (𝒯̂ A x) (𝒯̂ B y))
  centralParity : ∃ z : 𝒵₁.Aut, z ^ 2 = 1 ∧ (∀ g, z * g = g * z) ∧
    ∀ A (x : ℋ̃ A), 𝒵₁.action A z x = (𝒵₁.grade A).parity x
  /-- Footnote 27. Only if 𝓡 : B̄ ⟶ B is given can one form
  𝓡̂ 𝒯̂_B on ℋ̃_B. The statement quantifies over such 𝓡. It does
  not assert that one exists. -/
  𝓡𝒯_square : ∀ B (𝓡 : conjugateBoundary B ⟶ B) x,
    𝓡𝒯 𝒵₁ 𝓡 (𝓡𝒯 𝒵₁ 𝓡 x) =
      𝒵₁.map (eqToHom (hermitianData.bar_sq_at rfl B) ≫ (Boundary.map hermitianData.bar).map 𝓡 ≫ 𝓡) x

theorem canonicalLaws : CanonicalLaws 𝒵₁ where
  toCanonical := canonical 𝒵₁
  koszul := 𝒵₁.koszul_square
  square_eq_id := 𝒯_square_eq_id 𝒵₁
  natural_iso := 𝒯_natural_iso 𝒵₁
  even := 𝒯_even 𝒵₁
  antiunitary_one := 𝒯_one 𝒵₁
  tensor _ _ := 𝒯_tensor 𝒵₁
  centralParity := by
    obtain ⟨z,hz,hc,h⟩ := central_parity 𝒵₁
    exact ⟨z,hz,hc,fun A x => (h A x).trans ((canonical 𝒵₁).spin_statistics A x)⟩
  𝓡𝒯_square _ := 𝓡𝒯_square 𝒵₁

/-- G is the maximal group of unitary symmetries under which the sources
in 𝓧 are neutral. Its action on each ℋ̃_B is jointly continuous. -/
structure FullGroup : Prop where
  compact : CompactSpace 𝒵₁.Aut
  hausdorff : T2Space 𝒵₁.Aut
  group : IsTopologicalGroup 𝒵₁.Aut
  continuous : ∀ A, Continuous (fun p : 𝒵₁.Aut × ℋ̃ A => 𝒵₁.action A p.1 p.2)
  maximal : ∀ a, SymmetryWithNeutralSources 𝒵₁ a ↔ ∃! g : 𝒵₁.Aut, ∀ A x, 𝒵₁.action A g x = a A x
  antiunitary : ∀ (g : 𝒵₁.Aut) A x,
    𝒵₁.action (conjugateBoundary A) g (𝒯̂ A x) = 𝒯̂ A (𝒵₁.action A g x)

theorem fullGroup (h : CompactSpace 𝒵₁.Aut) : FullGroup 𝒵₁ where
  compact := h
  hausdorff := inferInstance
  group := inferInstance
  continuous := (𝒵₁.evolution.symmetrySystem 𝒵₁.toQFTWithBilinearTensorMap.gradedTensor.constraints).continuous_action
  maximal := symmetryWithNeutralSources_iff 𝒵₁
  antiunitary := action_𝒯 𝒵₁

/-- Passing to all representatives leaves the set of prepared vectors
unchanged. This works for arbitrary boundary-dependent presentations. -/
theorem Reconstruction.invariants_on
    (h : cylinders.Reconstruction.{y,z} ht partitionFunction)
    {F : Boundary.{w} Component → Type*}
    (π : ∀ A, F A → BordismIsoClass boundaryFunctor hermitianData (emptyBoundary) A) (hp : ∀ A,
      Function.Surjective (π A))
    (𝒵₂ : cylinders.Theory.{y} ht partitionFunction) :
    FullGroup 𝒵₂ ∧ ∀ A, (Submodule.span ℂ (Set.range
      (fun m : F A => 𝒵₂.evolution.op (π A m) 𝒵₂.evolution.one))).topologicalClosure =
        fixedSubspace (𝒵₂.action A) := by
  obtain ⟨hc,_,_,he⟩ := h.invariance 𝒵₂
  refine ⟨fullGroup 𝒵₂ hc,fun A => ?_⟩
  rw [← he A]
  congr 2
  ext x
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨π A m,rfl⟩
  · rintro ⟨f,rfl⟩
    obtain ⟨m,rfl⟩ := hp A f
    exact ⟨m,rfl⟩

end Cylinders
end UnitaryBordism
end Wormholes
