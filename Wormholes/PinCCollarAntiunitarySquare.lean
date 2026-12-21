module

public import Wormholes.PinCCoverRhoIdentities
public import Wormholes.PinCCoframeSquare

/-!
# Changing the outgoing boundary identification of a Pinᶜ cylinder

For these collars, the boundary automorphism inducing 𝒯̂² acts
trivially whenever it is represented by an isomorphism of the given
fields. To deduce the statement on states, we require the action
on C_B(β) for some β > 0 to be induced by that isomorphism.
This condition is stated before applying ζ.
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

open PinC.Collar

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] {w : ℝ}
  (X : PinC.Collar V L w) (unitVector : L) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)
  (F : Obj → OrientedCoverWithNormal V) (m : ∀ {R S}, boundaryOps.Iso R S → (F R ⟶ F S))
  (hc : ∀ {R S U}, ∀ (u : boundaryOps.Iso S U) (v : boundaryOps.Iso R S), m (boundaryOps.comp u v) = m v ≫ m u)
  (e₀ : F A ⟶ coverWithNormal unitVector X)
  (e₁ : F (hermitianStructure.dual (bordisms.bar A)) ⟶ (coverWithNormal unitVector X).conjugate.reversed)
  (e₃ : F (hermitianStructure.dual (hermitianStructure.dual (bordisms.bar (bordisms.bar A)))) ⟶
    (coverWithNormal unitVector X).conjugate.conjugate.reversed.reversed)
  (hf : m (hermitianStructure.rho A) ≫ e₁ = e₀ ≫ PinC.Collar.rho unitVector he hL X)
  (hg : m (hermitianStructure.inverseDualIso (hermitianStructure.rho (bordisms.bar A))) ≫ e₃ =
    e₁ ≫ (OrientedCoverWithNormal.reverseArrowOfTime V).map (rhoOnConjugate unitVector he hL X))
  (hη : m (identityAlong boundaryOps h) ≫ m (hermitianStructure.eta (bordisms.bar (bordisms.bar A))) ≫ e₃ ≫
    eqToHom (coverWithNormal unitVector X).conjugate.conjugate.reversed_twice = e₀ ≫
      (coverWithNormal unitVector X).doubleConjugation)
  (hz : m (boundaryOps.twist A) ≫ e₀ = e₀ ≫ inducedCoverMap unitVector (twist X))

include hc hf hg hη hz

theorem collar_𝒯SquareIso_map : m (hermitianStructure.𝒯SquareIso A h) = 𝟙 (F A) :=
  (hermitianStructure.map_𝒯SquareIso_iff_legs A h F m hc e₀ e₁ e₃ _ _ _ _ _ hf hg hη hz).mpr
    (PinC.Collar.inverseDualCompRho_eq_inducedCoverMap_twist unitVector he hL X)

/-- The automorphism inducing 𝒯̂² is determined on the bundle without
assuming that all abstract boundary isomorphisms are detected by m. -/
theorem collar_𝒯SquareIso_eq_id (p : X ⟶ X)
    (hp : m (hermitianStructure.𝒯SquareIso A h) ≫ e₀ = e₀ ≫ inducedCoverMap unitVector p) : p = 𝟙 X := by
  apply inducedCoverMap_injective unitVector
  have hi : inducedCoverMap unitVector (𝟙 X) = 𝟙 (coverWithNormal unitVector X) :=
    (toOrientedCover unitVector).map_id X
  rw [hi, ← cancel_epi e₀, ← hp, hermitianStructure.collar_𝒯SquareIso_map A h X unitVector he hL F m
    hc e₀ e₁ e₃ hf hg hη hz, Category.id_comp, Category.comp_id]

variable (s : ℝ) (relabel : (X ⟶ X) → bordisms.Hom A A)
  (hpost : ∀ u : boundaryOps.Iso A A, ∃ p : X ⟶ X, m u ≫ e₀ = e₀ ≫ inducedCoverMap unitVector p ∧
    boundaryOps.post u (cylinders.cyl A s) = relabel p)

include hpost

theorem collar_𝒯SquareIso_cylinder :
    boundaryOps.post (hermitianStructure.𝒯SquareIso A h) (cylinders.cyl A s) = cylinders.cyl A s := by
  obtain ⟨p,hp,hu⟩ := hpost (hermitianStructure.𝒯SquareIso A h)
  have h₀ := hermitianStructure.collar_𝒯SquareIso_eq_id A h X unitVector he hL F m hc e₀ e₁ e₃ hf hg hη hz p hp
  obtain ⟨q,hq,hv⟩ := hpost (boundaryOps.ident A)
  have hi : m (boundaryOps.ident A) = 𝟙 (F A) := by
    apply (cancel_mono (m (boundaryOps.ident A))).mp
    rw [← hc, boundaryGeometry.carrier.ident_comp, Category.id_comp]
  have h₁ : q = 𝟙 X := by
    apply hermitianStructure.collar_𝒯SquareIso_eq_id A h X unitVector he hL F m hc e₀ e₁ e₃ hf hg hη hz
    rw [hermitianStructure.collar_𝒯SquareIso_map A h X unitVector he hL F m hc e₀ e₁ e₃ hf hg hη hz,
      ← hi, hq]
  erw [boundaryGeometry.action.ident, h₁] at hv
  exact hu.trans ((congrArg relabel h₀).trans hv.symm)

universe d k
variable (Y : Diagrams boundaryGeometry) {partitionFunction : PartitionFunction bordisms.reflection}
  {traceFolds : bordisms.tracePairingData.TraceFolds}
  (hs : 0 < s)

include hs

include traceFolds in
theorem collar_𝒯_square_eq_id (𝒵 : FunctorialQFT.{k} boundaryOps partitionFunction) :
    ∀ x : 𝒵.evolution.stateSpace A, HEq (Y.𝒯 𝒵 (conjugateBoundary A) (Y.𝒯 𝒵 A x)) x := by
  refine (forall_congr' (hermitianStructure.𝒯_square_eq_id_iff_𝒯SquareIso A h Y 𝒵)).mpr ?_
  refine (𝒵.map_one_cylinder_iff Y.laws boundaryGeometry traceFolds (hermitianStructure.𝒯SquareIso A h) s
    hs).mpr ?_
  exact congrArg (bordisms.tracePairingData.ket partitionFunction)
    (hermitianStructure.collar_𝒯SquareIso_cylinder A h X unitVector he hL F m hc
    e₀ e₁ e₃ hf hg hη hz s relabel hpost)

variable (sectors : SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (T : Y.laws.TensoratorMatrices sectors) (hT : T ∈ Y.laws.coherentTensorators sectors
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯
local notation "𝒯̂" => extended𝒯 Y.laws boundaryGeometry sectors T hT

theorem collar_extended𝒯_square_eq_id :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{d}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (conjugateBoundary A)
        (𝒯̂ A x)) x := by
  refine (hermitianStructure.extended𝒯_square_eq_id_iff_𝒯SquareIso.{u,v,r,i,a,d} A h Y sectors T hT).mpr ?_
  refine (post_one_cylinder_iff Y.laws partitionFunction traceFolds (hermitianStructure.𝒯SquareIso A h) s
    hs).mp ?_
  exact congrArg (bordisms.tracePairingData.ket partitionFunction)
    (hermitianStructure.collar_𝒯SquareIso_cylinder A h X unitVector he hL F m hc
    e₀ e₁ e₃ hf hg hη hz s relabel hpost)

end Wormholes.Bordisms.HermitianStructure
