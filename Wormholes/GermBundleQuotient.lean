module

public import Wormholes.GermBundleIsomorphisms

/-!
# Isomorphism classes of closed 𝓧-manifolds with a discrete principal bundle

Quotient by isomorphisms of the manifold with all its data, including
the bundle. This gives the set of bordisms ∅ → ∅ in this example.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open CategoryTheory Outward
open Spacetime (spaces rule)

universe u v h w z t
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} (pullbacks : Pullbacks (rule smoothModel)
    sheaves)
  {G : Type t} [Group G]

def Related (x y : ClosedXManifold pullbacks G) : Prop :=
  Nonempty (BundleIso pullbacks x.1 y.1 x.2 y.2)

theorem related_iff (x y : ClosedXManifold pullbacks G) :
    Related pullbacks x y ↔ Nonempty (whole pullbacks x.1 x.2 ≅ whole pullbacks y.1 y.2) :=
  (Equiv.ofBijective _ (change_bijective pullbacks x.1 y.1 x.2 y.2)).nonempty_congr

def closedIsoSetoid (G : Type t) [Group G] : Setoid (ClosedXManifold pullbacks G) where
  r := Related pullbacks
  iseqv := by
    constructor
    · intro x
      exact (related_iff pullbacks x x).mpr ⟨Iso.refl _⟩
    · intro x y h
      obtain ⟨i⟩ := (related_iff pullbacks x y).mp h
      exact (related_iff pullbacks y x).mpr ⟨i.symm⟩
    · intro x y z h k
      obtain ⟨i⟩ := (related_iff pullbacks x y).mp h
      obtain ⟨j⟩ := (related_iff pullbacks y z).mp k
      exact (related_iff pullbacks x z).mpr ⟨i ≪≫ j⟩

variable {N : Type*} [Groupoid N] {Φ : N ⥤ RegionWithBundle pullbacks.action G}
  (hermitianData : Boundary.HermitianData N) (boundaryModel : Set ModelSpace) (σ : ∀ i : N,
    Sides (Φ.obj i).base.region.carrier)

theorem toClosed_eq (x y : ClosedXManifold pullbacks G) :
    toClosed.{u,v,h,w,z,t} pullbacks hermitianData boundaryModel σ x = toClosed pullbacks hermitianData
      boundaryModel σ y ↔ Related pullbacks x y :=
  change_iff pullbacks hermitianData boundaryModel σ x.1 y.1 x.2 y.2

def closedEquiv : Quotient (closedIsoSetoid pullbacks G) ≃
    BordismIsoClass (outgoingRegions.{u,v,h,w,z,t} boundaryModel σ).restriction hermitianData
      (Boundary.empty N) (Boundary.empty N) := by
  let c := Quotient.lift (s := closedIsoSetoid pullbacks G) (toClosed.{u,v,h,w,z,t} pullbacks hermitianData
    boundaryModel σ)
    (fun x y h => (toClosed_eq pullbacks hermitianData boundaryModel σ x y).mpr h)
  refine Equiv.ofBijective c ⟨?_, ?_⟩
  · intro x y
    induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
        exact fun h => Quotient.sound ((toClosed_eq pullbacks hermitianData boundaryModel σ x y).mp h)
  · intro y
    obtain ⟨x, rfl⟩ := toClosed_surjective pullbacks hermitianData boundaryModel σ y
    exact ⟨Quotient.mk _ x, rfl⟩

theorem closedEquiv_mk (x : ClosedXManifold pullbacks G) :
    closedEquiv.{u,v,h,w,z,t} pullbacks hermitianData boundaryModel σ (Quotient.mk _ x) =
      toClosed pullbacks hermitianData boundaryModel σ x := rfl

end Wormholes.Spatial.Germ.RegionWithBundle
