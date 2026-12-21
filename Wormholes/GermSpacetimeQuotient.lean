module

public import Wormholes.GermSpacetimeClasses

/-!
# Closed 𝓧-manifolds up to 𝓧-isomorphism

In this set-valued case an 𝓧-isomorphism is a diffeomorphism
f ∶ X → Y with f* y = x. The quotient of pairs (X, x) by this
relation is identified with the bordisms ∅ → ∅.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
open SectionGerm Outward
universe z
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} (pullbacks :
  Pullbacks (rule smoothModel) sheaves)
  {N : Type*} [Groupoid N] {Φ : N ⥤ StructuredRegion pullbacks.action}
  (hermitianData : Boundary.HermitianData N) (boundaryModel : Set ModelSpace) (σ : ∀ i : N,
    Sides (Φ.obj i).region.carrier)

abbrev ClosedXManifold (sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)) :=
  Σ X : Compact smoothModel, Global sheaves X

def Related (x y : ClosedXManifold sheaves) : Prop :=
  ∃ f : Diffeomorph smoothModel smoothModel x.1.val.space y.1.val.space ∞, globalPull pullbacks x.1 y.1 f y.2 =
    x.2

theorem related_iff (x y : ClosedXManifold sheaves) :
    Related pullbacks x y ↔ Nonempty (whole pullbacks x.1 x.2 ≅ whole pullbacks y.1 y.2) :=
  (whole_iso_iff pullbacks x.1 y.1 x.2 y.2).symm

def closedIsoSetoid : Setoid (ClosedXManifold sheaves) where
  r := Related pullbacks
  iseqv := by
    constructor
    · intro x
      exact (related_iff pullbacks _ _).mpr ⟨Iso.refl _⟩
    · intro x y h
      obtain ⟨e⟩ := (related_iff pullbacks _ _).mp h
      exact (related_iff pullbacks _ _).mpr ⟨e.symm⟩
    · intro x y z h k
      obtain ⟨e⟩ := (related_iff pullbacks _ _).mp h
      obtain ⟨f⟩ := (related_iff pullbacks _ _).mp k
      exact (related_iff pullbacks _ _).mpr ⟨e ≪≫ f⟩

def toClosed (x : ClosedXManifold sheaves) : BordismIsoClass (outgoingRegions.{u,v,h,w,z} boundaryModel
    σ).restriction hermitianData
    (Boundary.empty N) (Boundary.empty N) :=
  (closedRepresentatives pullbacks hermitianData boundaryModel σ).asClosed x.1 x.2

theorem toClosed_eq (x y : ClosedXManifold sheaves) :
    toClosed.{u,v,h,w,z} pullbacks hermitianData boundaryModel σ x = toClosed pullbacks hermitianData
      boundaryModel σ y ↔ Related pullbacks x y :=
  asClosed_eq_iff pullbacks hermitianData boundaryModel σ _ _ _ _

theorem toClosed_surjective : Function.Surjective (toClosed.{u,v,h,w,z} pullbacks hermitianData boundaryModel
    σ) := by
  intro t
  obtain ⟨Y,p,rfl⟩ := presentation t
  obtain ⟨X,x,h⟩ := (closedRepresentatives pullbacks hermitianData boundaryModel σ).covers Y p
  exact ⟨⟨X,x⟩,(closed_present_iff _ _).mpr h⟩

def closedEquiv : Quotient (closedIsoSetoid pullbacks) ≃ BordismIsoClass (outgoingRegions.{u,v,h,w,z}
    boundaryModel σ).restriction hermitianData
    (Boundary.empty N) (Boundary.empty N) := by
  let c : Quotient (closedIsoSetoid pullbacks) → BordismIsoClass (outgoingRegions.{u,v,h,w,z} boundaryModel
    σ).restriction hermitianData
    (Boundary.empty N) (Boundary.empty N) := Quotient.lift (toClosed pullbacks hermitianData boundaryModel σ)
    (fun x y h => (toClosed_eq pullbacks hermitianData boundaryModel σ x y).mpr h)
  refine Equiv.ofBijective c ⟨?_,?_⟩
  · intro x y
    induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
        exact fun h => Quotient.sound ((toClosed_eq pullbacks hermitianData boundaryModel σ x y).mp h)
  · intro y
    obtain ⟨x,rfl⟩ := toClosed_surjective pullbacks hermitianData boundaryModel σ y
    exact ⟨Quotient.mk _ x,rfl⟩

theorem closedEquiv_mk (x : ClosedXManifold sheaves) :
    closedEquiv.{u,v,h,w,z} pullbacks hermitianData boundaryModel σ (Quotient.mk _ x) =
      toClosed pullbacks hermitianData boundaryModel σ x := rfl

end Wormholes.Spatial.Germ.Spacetime
