module

public import Wormholes.PinCBoundaryRotations
public import Wormholes.BUAntiunitaryThermalTest
public import Wormholes.GeometricDoubleRhoBoundary
public import Wormholes.BUAntiunitarySquareTest

/-!
# Testing 𝒯̂² = 1 using projected rotations

The geometric twist is read as a boundary map in the chosen coordinates.
In the presence of the specified leg actions, the remaining automorphism
is invisible on this coupled bundle exactly when the twist has the
specified line monodromy. We also give a single-amplitude test for a
possible kernel on further background fields.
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
  (g : PinCCollar.boundary c ⟶ PinCCollar.boundary c)
  (hz : m (boundaryOps.twist A) ≫ e₀ = e₀ ≫ g)

include hc hf hg he hz

theorem pinC_𝒯SquareIso_map_iff_detLineRotations :
    m (hermitianStructure.𝒯SquareIso A h) = 𝟙 (F A) ↔ PinCCollar.DetLineRotations c g := by
  refine (hermitianStructure.map_𝒯SquareIso_iff_legs A h F m hc e₀ e₁ e₃ _ _ _ _ g hf hg he hz).trans ?_
  change PinCCollar.inverseDualCompRho c = g ≫ boundaryDoubleConjugation (X) ↔ _
  rw [PinCCollar.detLineRotations_iff, PinCCollar.inverseDualCompRho_eq_twist, cancel_mono, eq_comm]

theorem pinC_𝒯SquareIso_iff_frameRotations (hi : Function.Injective (m (R := A) (S := A)))
    (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0) :
    hermitianStructure.𝒯SquareIso A h = boundaryOps.ident A ↔ PinCCollar.FrameRotations c g := by
  refine (hermitianStructure.𝒯SquareIso_iff_legs_of_injective A h F m hc e₀ e₁ e₃ _ _ _ _ g hf hg he hz
    hi).trans ?_
  change PinCCollar.inverseDualCompRho c = g ≫ boundaryDoubleConjugation (X) ↔ _
  rw [PinCCollar.frameRotations_iff c v w hv hw hvw, PinCCollar.inverseDualCompRho_eq_twist,
    cancel_mono, eq_comm]

variable (hrotation : PinCCollar.FrameRotations c g)

include hrotation

theorem pinC_𝒯SquareIso_map_of_rotations : m (hermitianStructure.𝒯SquareIso A h) = 𝟙 (F A) :=
  (hermitianStructure.pinC_𝒯SquareIso_map_iff_detLineRotations A h c F m hc e₀ e₁ e₃ hf hg he g hz).mpr
    ((PinCCollar.detLineRotations_iff c g).mpr (PinCCollar.frameRotations_twist c hrotation))

universe d k
variable (Y : Diagrams boundaryGeometry) {partitionFunction : PartitionFunction bordisms.reflection}
  {traceFolds : bordisms.tracePairingData.TraceFolds}
  (s : ℝ) (hs : 0 < s)
  (hker : ∀ f : boundaryOps.Iso A A, m f = 𝟙 (F A) →
    (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post f (cylinders.cyl A s)))).re =
      (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s))).re)

include hs hker

include traceFolds in
theorem pinC_𝒯_of_rotations (𝒵 : FunctorialQFT.{k} boundaryOps partitionFunction) :
    ∀ x : 𝒵.evolution.stateSpace A, HEq (Y.𝒯 𝒵 (conjugateBoundary A) (Y.𝒯 𝒵 A x)) x :=
  (hermitianStructure.𝒯_square_eq_id_iff_amplitude A h Y 𝒵 traceFolds s hs).mpr
    (hker _ (hermitianStructure.pinC_𝒯SquareIso_map_of_rotations A h c F m hc e₀ e₁ e₃ hf hg he g hz hrotation))

variable (sectors : SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (T : Y.laws.TensoratorMatrices sectors) (hT : T ∈ Y.laws.coherentTensorators sectors
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯
local notation "𝒯̂" => extended𝒯 Y.laws boundaryGeometry sectors T hT

theorem pinC_extended𝒯_of_rotations :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{d}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (conjugateBoundary A)
        (𝒯̂ A x)) x :=
  (hermitianStructure.extended𝒯_square_eq_id_iff_amplitude.{u,v,r,i,a,d} A h Y traceFolds sectors T hT s hs).mpr
    (hker _ (hermitianStructure.pinC_𝒯SquareIso_map_of_rotations A h c F m hc e₀ e₁ e₃ hf hg he g hz hrotation))

end Wormholes.Bordisms.HermitianStructure
