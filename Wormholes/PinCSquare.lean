module

public import Wormholes.PinCBoundary
public import Wormholes.GeometricDoubleRhoBoundary
public import Wormholes.BUAntiunitarySquareTest

/-!
# The identity 𝒯̂² = 1 tested on coupled collars

The lift through the joint cover can see the central phase. It suffices to
detect equality of automorphisms at the chosen boundary. We use the
actions of the individual maps and the assumed gluing identities.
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

open CategoryTheory PinPlus Spatial.Germ Spatial.Germ.OrientedCoverWithNormal

universe w p q n j l z

variable {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]
  {I : Type w} [Finite I] (c : I → PinCCollar.{p,q,n,j,l} V)

local notation "X" => PinCCollar.boundary c

variable (F : Obj → Spatial.Boundary.{w} (OrientedCoverWithNormal.{max z n, max z n} V))
  (m : ∀ {R S}, boundaryOps.Iso R S → (F R ⟶ F S))
  (hc : ∀ {R S U} (u : boundaryOps.Iso S U) (v : boundaryOps.Iso R S), m (boundaryOps.comp u v) = m v ≫ m u)
  (e₀ : F A ⟶ PinCCollar.boundary c)
  (e₁ : F (hermitianStructure.dual (bordisms.bar A)) ⟶
    (boundaryReverseArrowOfTime V).obj ((boundaryBar V).obj (PinCCollar.boundary c)))
  (e₃ : F (hermitianStructure.dual (hermitianStructure.dual (bordisms.bar (bordisms.bar A)))) ⟶
    (boundaryReverseArrowOfTime V).obj ((boundaryReverseArrowOfTime V).obj
      ((boundaryBar V).obj ((boundaryBar V).obj (PinCCollar.boundary c)))))
  (hf : m (hermitianStructure.rho A) ≫ e₁ = e₀ ≫ PinCCollar.boundaryRho c)
  (hg : m (hermitianStructure.inverseDualIso (hermitianStructure.rho (bordisms.bar A))) ≫ e₃ =
    e₁ ≫ (boundaryReverseArrowOfTime V).map (PinCCollar.boundaryRhoOnConjugate c))
  (he : m (identityAlong boundaryOps h) ≫ m (hermitianStructure.eta (bordisms.bar (bordisms.bar A))) ≫ e₃ ≫
    eqToHom (Functor.congr_obj (boundaryReverseArrowOfTime_involutive V)
      ((boundaryBar V).obj ((boundaryBar V).obj (PinCCollar.boundary c)))) =
        e₀ ≫ boundaryDoubleConjugation (PinCCollar.boundary c))
  (hz : m (boundaryOps.twist A) ≫ e₀ =
    e₀ ≫ Spatial.Boundary.twist (deckIso V) (PinCCollar.boundary c))

include hc hf hg he hz

theorem pinC_𝒯SquareIso_map :
    m (hermitianStructure.𝒯SquareIso A h) = 𝟙 (F A) :=
  (hermitianStructure.map_𝒯SquareIso_iff_legs A h F m hc e₀ e₁ e₃ _ _ _ _ _ hf hg he hz).mpr
    (PinCCollar.inverseDualCompRho_eq_twist c)

variable (hi : Function.Injective (m (R := A) (S := A)))

include hi

theorem pinC_𝒯SquareIso : hermitianStructure.𝒯SquareIso A h = boundaryOps.ident A :=
  (hermitianStructure.𝒯SquareIso_iff_legs_of_injective A h F m hc e₀ e₁ e₃ _ _ _ _ _ hf hg he hz hi).mpr
    (PinCCollar.inverseDualCompRho_eq_twist c)

variable (Y : Diagrams boundaryGeometry)

include Y

theorem pinC_post_identity {R : Obj} (f : bordisms.Hom R A) :
    boundaryOps.post (boundaryOps.double A) f = boundaryOps.post (identityAlong boundaryOps h) f := by
  erw [hermitianStructure.post_𝒯SquareIso A h Y,
    hermitianStructure.pinC_𝒯SquareIso A h c F m hc e₀ e₁ e₃ hf hg he hz hi, boundaryGeometry.action.ident]

universe d k
variable {partitionFunction : PartitionFunction bordisms.reflection}
  (𝒵 : FunctorialQFT.{k} boundaryOps partitionFunction)

theorem pinC_𝒯_square_eq_id (x : 𝒵.evolution.stateSpace A) :
    HEq (Y.𝒯 𝒵 (conjugateBoundary A) (Y.𝒯 𝒵 A x)) x := by
  rw [hermitianStructure.𝒯_square_eq_id_iff_𝒯SquareIso A h Y 𝒵 x,
    hermitianStructure.pinC_𝒯SquareIso A h c F m hc e₀ e₁ e₃ hf hg he hz hi, 𝒵.ident]

variable {traceFolds : bordisms.tracePairingData.TraceFolds} (sectors :
  SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (T : Y.laws.TensoratorMatrices sectors) (hT : T ∈ Y.laws.coherentTensorators sectors
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯
local notation "𝒯̂" => extended𝒯 Y.laws boundaryGeometry sectors T hT

theorem pinC_extended𝒯_square_eq_id :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{d}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (conjugateBoundary A)
        (𝒯̂ A x)) x := by
  refine (hermitianStructure.extended𝒯_square_eq_id_iff_𝒯SquareIso.{u,v,r,i,a,d} A h Y sectors T hT).mpr ?_
  intro s _
  erw [hermitianStructure.pinC_𝒯SquareIso A h c F m hc e₀ e₁ e₃ hf hg he hz hi, boundaryGeometry.action.ident]

end Wormholes.Bordisms.HermitianStructure
