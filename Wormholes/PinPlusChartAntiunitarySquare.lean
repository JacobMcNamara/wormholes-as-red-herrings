module

public import Wormholes.PinCSquare
public import Wormholes.PinCCollarAntiunitarySquare
public import Wormholes.SpatialPostcompose
public import Wormholes.SpatialBoundaryFaithful
public import Wormholes.GermMapBoundaryIdentifications

/-!
# The identity 𝒯̂² = 1 on a finite family of spatial manifolds

The action changes the outgoing boundary identification. The functor
on components is faithful and takes θ to the deck transformation.
The statements about ρ and reversal of the arrow of time twice are
explicit compatibility hypotheses.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

open Filter
open scoped Topology

open CategoryTheory TracePairingData TracePairingData.CBU Spatial Spatial.Germ
    Spatial.Germ.OrientedCoverWithNormal
open PinPlus

universe w u v z k r m l a c o

variable {Component : Type u} [Groupoid.{v} Component] {N : Type z} [Groupoid.{k} N]
  {Closed : Type c} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {bordisms : Bordisms.{c,_,r} Closed (Boundary.{w} Component)} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {I O : N ⥤ Boundary.{w} Component}
  (charts : ∀ X Y, bordisms.Hom X Y ≃ BordismRep.Class I O X Y)
  (h₀ : bordisms.empty = Boundary.empty Component) (h₂ : bordisms.disj = Boundary.sum)
  (θ : 𝟭 Component ≅ 𝟭 Component) (d : ∀ A, Boundary.ComponentwiseIso A (bordisms.bar (bordisms.bar A)))

local notation "boundaryOps" => Boundary.operationsOfBoundaryIsos (bordisms := bordisms.tracePairingData) charts
  (cylinders.ketBordisms ht conjugation) h₀ h₂ θ d

variable {E : (Boundary.operationsOfBoundaryIsos (bordisms := bordisms.tracePairingData) charts
  (cylinders.ketBordisms ht conjugation)
    h₀ h₂ θ d).BoundaryGeometry.{o}} (hermitianStructure : HermitianStructure E)
  (A : Boundary.{w} Component) (h : A = bordisms.bar (bordisms.bar A))
  {V : Type a} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]
  (F : Component ⥤ OrientedCoverWithNormal.{max a m, max a m} V) [F.Faithful]
  (hθ : ∀ X : Component, F.mapIso (θ.app X) = (deckIso V).app (F.obj X))

universe j₁ j₂ j₃
variable {T₀ : Type w} [Finite T₀] (src : T₀ → PinCCollar.{j₁,j₂,m,j₃,l} V)

variable (e₀ : (Boundary.map.{w} F).obj A ⟶ PinCCollar.boundary src)
  (e₁ : (Boundary.map.{w} F).obj (hermitianStructure.dual (bordisms.bar A)) ⟶
    (boundaryReverseArrowOfTime V).obj ((boundaryBar V).obj (PinCCollar.boundary src)))
  (e₃ : (Boundary.map.{w} F).obj (hermitianStructure.dual (hermitianStructure.dual (bordisms.bar
    (bordisms.bar A)))) ⟶
    (boundaryReverseArrowOfTime V).obj ((boundaryReverseArrowOfTime V).obj ((boundaryBar V).obj
      ((boundaryBar V).obj (PinCCollar.boundary src)))))
  (hf : (Boundary.map.{w} F).map (hermitianStructure.rho A) ≫ e₁ = e₀ ≫ PinCCollar.boundaryRho src)
  (hg : (Boundary.map.{w} F).map (hermitianStructure.inverseDualIso (hermitianStructure.rho (bordisms.bar
    A))) ≫ e₃ =
    e₁ ≫ (boundaryReverseArrowOfTime V).map (PinCCollar.boundaryRhoOnConjugate src))
  (hη : (Boundary.map.{w} F).map (identityAlong (Boundary.operationsOfBoundaryIsos (bordisms :=
    bordisms.tracePairingData)
    charts (cylinders.ketBordisms ht conjugation) h₀ h₂ θ d) h) ≫
      (Boundary.map.{w} F).map (hermitianStructure.eta (bordisms.bar (bordisms.bar A))) ≫ e₃ ≫
    eqToHom (Functor.congr_obj (boundaryReverseArrowOfTime_involutive V)
      ((boundaryBar V).obj ((boundaryBar V).obj (PinCCollar.boundary src)))) =
      e₀ ≫ boundaryDoubleConjugation (PinCCollar.boundary src))

include hf hg hη hθ

omit [F.Faithful] in
theorem chart_𝒯SquareIso_map :
    (Boundary.map.{w} F).map (hermitianStructure.𝒯SquareIso A h) = 𝟙 ((Boundary.map.{w} F).obj A) := by
  refine hermitianStructure.pinC_𝒯SquareIso_map A h src (Boundary.map.{w} F).obj (fun u =>
    (Boundary.map.{w} F).map u)
    (fun u v => (Boundary.map.{w} F).map_comp v u) e₀ e₁ e₃ hf hg hη ?_
  change (Boundary.map.{w} F).map (Boundary.twist θ A) ≫ e₀ = _
  rw [Boundary.map_twist F θ (deckIso V) hθ]
  exact (boundaryTwist_natural e₀).symm

theorem chart_𝒯SquareIso_fixed {U : Boundary.{w} Component} (p : bordisms.Hom U A) :
    (boundaryOps).post (hermitianStructure.𝒯SquareIso A h) p = p := by
  apply (charts U A).injective
  apply BordismRep.mapClass_injective (Boundary.map.{w} F)
  erw [Boundary.operationsOfBoundaryIsos_post (bordisms := bordisms.tracePairingData) charts
    (cylinders.ketBordisms ht conjugation) h₀ h₂ θ d
    (hermitianStructure.𝒯SquareIso A h) p, BordismRep.mapClass_post,
    hermitianStructure.chart_𝒯SquareIso_map charts h₀ h₂ θ d A h F hθ src e₀ e₁ e₃ hf hg hη,
    BordismRep.post_id]
  rfl

variable (Y : Diagrams E)

include Y

theorem chart_post_identity {U : Boundary.{w} Component} (p : bordisms.Hom U A) :
    (boundaryOps).post ((boundaryOps).double A) p = (boundaryOps).post (identityAlong (boundaryOps) h) p := by
  refine (hermitianStructure.post_𝒯SquareIso A h Y p).trans ?_
  exact congrArg ((boundaryOps).post (identityAlong (boundaryOps) h))
    (hermitianStructure.chart_𝒯SquareIso_fixed charts h₀ h₂ θ d A h F hθ src e₀ e₁ e₃ hf hg hη p)

universe y n
variable {partitionFunction : PartitionFunction bordisms.reflection} {traceFolds :
  bordisms.tracePairingData.TraceFolds}

include traceFolds in
theorem chart_𝒯_square_eq_id (𝒵 : FunctorialQFT.{y} (boundaryOps) partitionFunction) :
    ∀ x : 𝒵.evolution.stateSpace A, HEq (Y.𝒯 𝒵 (bordisms.bar A) (Y.𝒯 𝒵 A x)) x := by
  refine (forall_congr' (hermitianStructure.𝒯_square_eq_id_iff_𝒯SquareIso A h Y 𝒵)).mpr ?_
  refine (𝒵.map_one_cylinder_iff Y.laws E traceFolds (hermitianStructure.𝒯SquareIso A h) 1 one_pos).mpr ?_
  exact congrArg (bordisms.tracePairingData.ket partitionFunction)
    (hermitianStructure.chart_𝒯SquareIso_fixed charts h₀ h₂ θ d A h F hθ src e₀ e₁ e₃ hf hg hη
      (cylinders.cyl A 1))

variable (sectors : SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (T : Y.laws.TensoratorMatrices sectors) (hT : T ∈ Y.laws.coherentTensorators sectors E.unitorLaws E.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯
local notation "𝒯̂" => extended𝒯 Y.laws E sectors T hT

theorem chart_extended𝒯_square_eq_id :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{n}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (bordisms.bar A)
        (𝒯̂ A x)) x := by
  refine (hermitianStructure.extended𝒯_square_eq_id_iff_𝒯SquareIso A h Y sectors T hT).mpr ?_
  intro s _
  exact congrArg (bordisms.tracePairingData.ket partitionFunction)
    (hermitianStructure.chart_𝒯SquareIso_fixed charts h₀ h₂ θ d A h F hθ src e₀ e₁ e₃ hf hg hη
      (cylinders.cyl A s))

end Wormholes.Bordisms.HermitianStructure
