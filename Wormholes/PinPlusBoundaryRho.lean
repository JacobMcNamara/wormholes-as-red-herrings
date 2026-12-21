module

public import Wormholes.GermBoundaryRhoComposites
public import Wormholes.PinPlusCollarRhoIdentities

/-!
# The identity and the twist on a disjoint union of product collars

Every component may have its own base, model, cover and auxiliary line.
The frame space is shared. Both compositions start with ρ_B and use
the same identification after reversing the arrow of time twice.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CategoryTheory
open Wormholes.Spatial
open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.OrientedCoverWithNormal

universe w u v m j l r

/-- The input data for one product collar and its lift of ρ. -/
structure ProductCollar (V : Type r) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] where
  VectorSpace : Type u
  [normedE : NormedAddCommGroup VectorSpace]
  [spaceE : NormedSpace ℝ VectorSpace]
  ModelSpace : Type v
  [topologyH : TopologicalSpace ModelSpace]
  model : ModelWithCorners ℝ VectorSpace ModelSpace
  Base : Type m
  [topologyM : TopologicalSpace Base]
  [charted : ChartedSpace ModelSpace Base]
  Index : Type j
  cover : Index → Set Base
  frameCocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)
  atlas : PinAtlas model frameCocycle
  ho : ∀ i, IsOpen (cover i)
  base : Base → Index
  hb : ∀ x, x ∈ cover (base x)
  DetLine : Type l
  [normedL : NormedAddCommGroup DetLine]
  [innerL : InnerProductSpace ℝ DetLine]
  [finiteL : FiniteDimensional ℝ DetLine]
  unitVector : DetLine
  hd : ‖unitVector‖ = 1
  hL : Module.finrank ℝ DetLine = 1
  unitDet : UnitDetSection model frameCocycle DetLine
  unitNormal : UnitNormal model frameCocycle

namespace ProductCollar

attribute [instance] normedE spaceE topologyH topologyM charted normedL innerL finiteL

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

section Piece

variable (collar : ProductCollar V)

def orientedCover : OrientedCoverWithNormal V :=
  collar.atlas.orientedCover collar.ho collar.base collar.hb collar.unitVector collar.unitDet collar.unitNormal

def rhoOnCover : Hermitian collar.orientedCover :=
  collar.atlas.rhoOnCover collar.ho collar.base collar.hb collar.unitVector collar.hd collar.hL collar.unitDet
    collar.unitNormal

def rhoOnConjugate : Hermitian collar.orientedCover.conjugate :=
  collar.atlas.rhoOnConjugate collar.ho collar.base collar.hb collar.unitVector collar.hd collar.hL
    collar.unitDet collar.unitNormal

def rhoOnConjugateDual : Hermitian collar.orientedCover.conjugate.reversed :=
  collar.atlas.rhoOnConjugateDual collar.ho collar.base collar.hb collar.unitVector collar.hd collar.hL
    collar.unitDet collar.unitNormal

theorem slice_nonempty (h : Nonempty collar.Base) : Nonempty collar.orientedCover.cover.total.slice := by
  obtain ⟨x⟩ := h
  let p : (collar.atlas.pinCore collar.ho collar.base collar.hb).TotalSpace := ⟨x, (1 : pinPlus V)⟩
  exact ⟨Cylinder.zeroHomeomorph _ p⟩

end Piece

variable {I : Type w} [Finite I] (c : I → ProductCollar V)

local notation "conjugateBoundary" => boundaryBar V
local notation "reverseArrowOfTime" => boundaryReverseArrowOfTime V
local notation "X" => (fun i => orientedCover (c i))

def boundary : Boundary.{w} (OrientedCoverWithNormal V) := Boundary.family (X)

def boundaryRho : boundary c ⟶ (reverseArrowOfTime).obj ((conjugateBoundary).obj (boundary c)) :=
  familyHermitian (X) (fun i => (c i).rhoOnCover)

def boundaryRhoOnConjugate :
    (conjugateBoundary).obj (boundary c) ⟶ (reverseArrowOfTime).obj ((conjugateBoundary).obj ((conjugateBoundary).obj (boundary c))) :=
  familyHermitian (fun i => (c i).orientedCover.conjugate) (fun i => (c i).rhoOnConjugate)

def boundaryRhoOnConjugateDual :
    (reverseArrowOfTime).obj ((conjugateBoundary).obj (boundary c)) ⟶ (reverseArrowOfTime).obj ((reverseArrowOfTime).obj ((conjugateBoundary).obj ((conjugateBoundary).obj (boundary c)))) :=
  familyHermitian (fun i => (c i).orientedCover.conjugate.reversed) (fun i => (c i).rhoOnConjugateDual)

def doubleRho : boundary c ⟶ (conjugateBoundary).obj ((conjugateBoundary).obj (boundary c)) :=
  boundaryComparison (boundary c) (boundaryRho c) (boundaryRhoOnConjugateDual c)

def inverseDualCompRho : boundary c ⟶ (conjugateBoundary).obj ((conjugateBoundary).obj (boundary c)) :=
  boundaryComparison (boundary c) (boundaryRho c) ((reverseArrowOfTime).map (boundaryRhoOnConjugate c))

theorem doubleRho_eq_doubleConjugation : doubleRho c = boundaryDoubleConjugation (boundary c) :=
  boundaryComparison_doubleConjugation (X) (fun i => (c i).rhoOnCover) (fun i => (c i).rhoOnConjugateDual)
    (fun i => (c i).atlas.doubleRho_eq_doubleConjugation (c i).ho (c i).base (c i).hb
      (c i).unitVector (c i).hd (c i).hL (c i).unitDet (c i).unitNormal)

theorem inverseDualCompRho_eq_twist :
    inverseDualCompRho c = Boundary.twist (deckIso V) (boundary c) ≫ boundaryDoubleConjugation (boundary c) :=
  boundaryComparison_twist (X) (fun i => (c i).rhoOnCover) (fun i => (c i).rhoOnConjugate)
    (fun i => (c i).atlas.inverseDualCompRho_eq_twist (c i).ho (c i).base (c i).hb
      (c i).unitVector (c i).hd (c i).hL (c i).unitDet (c i).unitNormal)

theorem comparisons_ne (h : ∃ i, Nonempty (c i).Base) : doubleRho c ≠ inverseDualCompRho c := by
  obtain ⟨i, hi⟩ := h
  intro he
  rw [doubleRho_eq_doubleConjugation, inverseDualCompRho_eq_twist] at he
  apply boundaryTwist_ne (boundary c) ⟨i, (c i).slice_nonempty hi⟩
  apply (cancel_mono (boundaryDoubleConjugation (boundary c))).mp
  rw [Category.id_comp]
  exact he.symm

end ProductCollar

end Wormholes.PinPlus
