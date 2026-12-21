module

public import Wormholes.PinCTimeComparison
public import Wormholes.GeometricDoubleRhoBoundary
public import Wormholes.BUAntiunitarySquareTest

/-!
# From lifts preserving the connection to 𝒯̂² = 1

Check the two maps defined by the Hermitian structures on the
time-dependent bundle. The twist acts by a frame rotation.
The gluing identities and compatibility with the actions on the
bundle are hypotheses.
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

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] {X D J' : Type*}
  [TopologicalSpace X] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {U : J' → Set X} {w : ℝ} (c : PinC.Tube V D U w)
  (base : X → J') (hb : ∀ x, x ∈ U (base x))
  {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H X]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine] [FiniteDimensional ℝ DetLine]
  (d₀ : DetLine) (hd : ‖d₀‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (o : PinPlus.UnitDetSection smoothModel (c.slice.map (PinC.frame V)) DetLine)
  (n : PinPlus.UnitNormal smoothModel (c.slice.map (PinC.frame V)))
  (hs : c.Symmetric)
  (F : Obj → OrientedCoverWithNormal V)
  (m : ∀ {R S}, boundaryOps.Iso R S → (F R ⟶ F S))
  (hc : ∀ {R S U}, ∀ (u : boundaryOps.Iso S U) (v : boundaryOps.Iso R S), m (boundaryOps.comp u v) = m v ≫ m u)
  (e₀ : F A ⟶ (c.collar base hb d₀ hd hL o n).orientedCover)
  (e₁ : F (hermitianStructure.dual (bordisms.bar A)) ⟶
    (c.collar base hb d₀ hd hL o n).orientedCover.conjugate.reversed)
  (e₃ : F (hermitianStructure.dual (hermitianStructure.dual (bordisms.bar (bordisms.bar A)))) ⟶
    (c.collar base hb d₀ hd hL o n).orientedCover.conjugate.conjugate.reversed.reversed)
  (f : OrientedCoverWithNormal.Hermitian (c.collar base hb d₀ hd hL o n).orientedCover)
  (g : OrientedCoverWithNormal.Hermitian (c.collar base hb d₀ hd hL o n).orientedCover.conjugate)
  (z : (c.collar base hb d₀ hd hL o n).orientedCover ⟶ (c.collar base hb d₀ hd hL o n).orientedCover)
  (hf : m (hermitianStructure.rho A) ≫ e₁ = e₀ ≫ f)
  (hg : m (hermitianStructure.inverseDualIso (hermitianStructure.rho (bordisms.bar A))) ≫ e₃ = e₁ ≫
    (OrientedCoverWithNormal.reverseArrowOfTime V).map g)
  (he : m (identityAlong boundaryOps h) ≫ m (hermitianStructure.eta (bordisms.bar (bordisms.bar A))) ≫ e₃ ≫
    eqToHom (c.collar base hb d₀ hd hL o n).orientedCover.conjugate.conjugate.reversed_twice = e₀ ≫
      (c.collar base hb d₀ hd hL o n).orientedCover.doubleConjugation)
  (hz : m (boundaryOps.twist A) ≫ e₀ = e₀ ≫ z)
  (h₁ : c.HasReflectionLift base hb d₀ o n f.germ.top)
  (h₂ : c.HasReflectionLift base hb d₀ o.opposite n g.germ.top)
  (h₃ : PinC.IsFrameRotation c.slice c.isOpen base hb c.sliceContinuous d₀ o n z)

include hs hc hf hg he hz h₁ h₂ h₃

theorem tube_𝒯SquareIso_map : m (hermitianStructure.𝒯SquareIso A h) = 𝟙 (F A) :=
  (hermitianStructure.map_𝒯SquareIso_iff_legs A h F m hc e₀ e₁ e₃ _ _ _ _ _ hf hg he hz).mpr
    (c.time_inverseDualCompRho base hb d₀ hd hL o n hs f g z h₁ h₂ h₃)

variable (hi : Function.Injective (m (R := A) (S := A)))

include hi

theorem tube_𝒯SquareIso : hermitianStructure.𝒯SquareIso A h = boundaryOps.ident A :=
  (hermitianStructure.𝒯SquareIso_iff_legs_of_injective A h F m hc e₀ e₁ e₃ _ _ _ _ _ hf hg he hz hi).mpr
    (c.time_inverseDualCompRho base hb d₀ hd hL o n hs f g z h₁ h₂ h₃)

variable (Y : Diagrams boundaryGeometry)

include Y

theorem tube_post_identity {R : Obj} (l : bordisms.Hom R A) :
    boundaryOps.post (boundaryOps.double A) l = boundaryOps.post (identityAlong boundaryOps h) l := by
  erw [hermitianStructure.post_𝒯SquareIso A h Y,
    hermitianStructure.tube_𝒯SquareIso A h c base hb d₀ hd hL o n hs F m hc e₀ e₁ e₃ f g z
      hf hg he hz h₁ h₂ h₃ hi, boundaryGeometry.action.ident]

universe d k
variable {partitionFunction : PartitionFunction bordisms.reflection}
  (𝒵 : FunctorialQFT.{k} boundaryOps partitionFunction)

theorem tube_𝒯_square_eq_id (x : 𝒵.evolution.stateSpace A) :
    HEq (Y.𝒯 𝒵 (conjugateBoundary A) (Y.𝒯 𝒵 A x)) x := by
  rw [hermitianStructure.𝒯_square_eq_id_iff_𝒯SquareIso A h Y 𝒵 x,
    hermitianStructure.tube_𝒯SquareIso A h c base hb d₀ hd hL o n hs F m hc e₀ e₁ e₃ f g z
      hf hg he hz h₁ h₂ h₃ hi, 𝒵.ident]

variable {traceFolds : bordisms.tracePairingData.TraceFolds} (sectors :
  SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (T : Y.laws.TensoratorMatrices sectors) (hT : T ∈ Y.laws.coherentTensorators sectors
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯
local notation "𝒯̂" => extended𝒯 Y.laws boundaryGeometry sectors T hT

theorem tube_extended𝒯_square_eq_id :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{d}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (conjugateBoundary A)
        (𝒯̂ A x)) x := by
  refine (hermitianStructure.extended𝒯_square_eq_id_iff_𝒯SquareIso.{u,v,r,i,a,d} A h Y sectors T hT).mpr ?_
  intro s _
  erw [hermitianStructure.tube_𝒯SquareIso A h c base hb d₀ hd hL o n hs F m hc e₀ e₁ e₃ f g z
      hf hg he hz h₁ h₂ h₃ hi, boundaryGeometry.action.ident]

end Wormholes.Bordisms.HermitianStructure
