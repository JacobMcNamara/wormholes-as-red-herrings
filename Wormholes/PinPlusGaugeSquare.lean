module

public import Wormholes.PinPlusGaugeBoundary
public import Wormholes.GeometricDoubleRhoBoundary
public import Wormholes.BUAntiunitarySquareTest

/-!
# Testing 𝒯̂² on germs of the frame and gauge bundles

The joint representation need only detect automorphisms of the
one boundary in question. Its projection to frames is allowed to
forget nontrivial gauge transformations. The diagrams and actions
of the individual legs remain geometric inputs.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

open Filter
open scoped Topology

open TracePairingData TracePairingData.CBU

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry) (A : Obj)

local notation "conjugateBoundary" => bordisms.bar

variable (h : A = bordisms.bar (bordisms.bar A))

open CategoryTheory PinPlus PinPlus.GaugeCollar Spatial.Germ
open Spatial.Boundary (family)

universe w p q n j l g z

variable {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]
  {I : Type w} [Finite I] (c : I → GaugeCollar.{p,q,n,j,l,g} V)
  (F : Obj → Spatial.Boundary.{w} (FrameAndGaugeCovers.{max z n, max z n, n, g} V))
  (m : ∀ {R S}, boundaryOps.Iso R S → (F R ⟶ F S))
  (hc : ∀ {R S U} (u : boundaryOps.Iso S U) (v : boundaryOps.Iso R S), m (boundaryOps.comp u v) = m v ≫ m u)
  (e₀ : F A ⟶ family (fun i => (c i).label))
  (e₁ : F (hermitianStructure.dual (bordisms.bar A)) ⟶ family (fun i => (c i).label.conjugate.reversed))
  (e₃ : F (hermitianStructure.dual (hermitianStructure.dual (bordisms.bar (bordisms.bar A)))) ⟶
    family (fun i => (c i).label.conjugate.conjugate.reversed.reversed))
  (hf : m (hermitianStructure.rho A) ≫ e₁ = e₀ ≫ boundaryRho c)
  (hg : m (hermitianStructure.inverseDualIso (hermitianStructure.rho (bordisms.bar A))) ≫ e₃ = e₁ ≫
    boundaryInverseDualRhoBar c)
  (he : m (identityAlong boundaryOps h) ≫ m (hermitianStructure.eta (bordisms.bar (bordisms.bar A))) ≫
    e₃ ≫ eqToHom (twoReversals c) = e₀ ≫ eqToHom (twoConjugations c))
  (hz : m (boundaryOps.twist A) ≫ e₀ =
    e₀ ≫ Spatial.Boundary.twist (FrameAndGaugeCovers.deckIso V) (family (fun i => (c i).label)))

include hc hf hg he hz

theorem gauge_𝒯SquareIso_map :
    m (hermitianStructure.𝒯SquareIso A h) = 𝟙 (F A) :=
  (hermitianStructure.map_𝒯SquareIso_iff_legs A h F m hc e₀ e₁ e₃ _ _ _ _ _ hf hg he hz).mpr
    (family_inverseDualCompRho c)

variable (hi : Function.Injective (m (R := A) (S := A)))

include hi

theorem gauge_𝒯SquareIso : hermitianStructure.𝒯SquareIso A h = boundaryOps.ident A :=
  (hermitianStructure.𝒯SquareIso_iff_legs_of_injective A h F m hc e₀ e₁ e₃ _ _ _ _ _ hf hg he hz hi).mpr
    (family_inverseDualCompRho c)

variable (Y : Diagrams boundaryGeometry)

include Y

theorem gauge_post_identity {R : Obj} (f : bordisms.Hom R A) :
    boundaryOps.post (boundaryOps.double A) f = boundaryOps.post (identityAlong boundaryOps h) f := by
  erw [hermitianStructure.post_𝒯SquareIso A h Y,
    hermitianStructure.gauge_𝒯SquareIso A h c F m hc e₀ e₁ e₃ hf hg he hz hi, boundaryGeometry.action.ident]

universe d k
variable {partitionFunction : PartitionFunction bordisms.reflection}
  (𝒵 : FunctorialQFT.{k} boundaryOps partitionFunction)

theorem gauge_𝒯_square_eq_id (x : 𝒵.evolution.stateSpace A) :
    HEq (Y.𝒯 𝒵 (conjugateBoundary A) (Y.𝒯 𝒵 A x)) x := by
  rw [hermitianStructure.𝒯_square_eq_id_iff_𝒯SquareIso A h Y 𝒵 x,
    hermitianStructure.gauge_𝒯SquareIso A h c F m hc e₀ e₁ e₃ hf hg he hz hi, 𝒵.ident]

variable {traceFolds : bordisms.tracePairingData.TraceFolds} (sectors :
  SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (T : Y.laws.TensoratorMatrices sectors) (hT : T ∈ Y.laws.coherentTensorators sectors
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯
local notation "𝒯̂" => extended𝒯 Y.laws boundaryGeometry sectors T hT

theorem gauge_extended𝒯_square_eq_id :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{d}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (conjugateBoundary A)
        (𝒯̂ A x)) x := by
  refine (hermitianStructure.extended𝒯_square_eq_id_iff_𝒯SquareIso.{u,v,r,i,a,d} A h Y sectors T hT).mpr ?_
  intro s _
  erw [hermitianStructure.gauge_𝒯SquareIso A h c F m hc e₀ e₁ e₃ hf hg he hz hi, boundaryGeometry.action.ident]

end Wormholes.Bordisms.HermitianStructure
