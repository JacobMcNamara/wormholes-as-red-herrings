module

public import Wormholes.PinCCollarHermitianEquations
public import Wormholes.SpatialSourceReconstruction

/-!
# Reconstruction over the finite coupled collar groupoid

This is conditional on the extension of these boundaries to a
bordism system with the stated interior hypotheses. The component
and finite-family sign calculations require no additional inputs.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial.Germ
open Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

open TracePairingData TracePairingData.CBU Wormholes.Spatial
open Boundary (empty ComponentwiseIso)
open Boundary.HermitianData (Compatible ConjugationAndKetLaws bordismIdentities)

universe w c z h y y'

variable {d : Axis L}

variable {Closed : Type c} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {bordisms : Bordisms.{c,_,z} Closed (Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d))}
    {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {J : Bordisms.Conjugation cylinders}
  {he : bordisms.empty = empty (CollarWithReflections.{r,l,u,v,m,j,a} V b d)} {hs : bordisms.disj = Boundary.sum}
  {post : ∀ {X Y Z}, ComponentwiseIso Y Z → bordisms.Hom X Y → bordisms.Hom X Z}
  (e : bordisms.bar = (Boundary.map (bar d)).obj)
  (T : (boundaryData d).PartialDuality he hs post ((boundaryData d).doubleRho e (bar_reverseArrowOfTime d)) ht J)
  (E : ((boundaryData d).ops he hs post ((boundaryData d).doubleRho e (bar_reverseArrowOfTime d)) ht
    J).BoundaryGeometry.{h})
  (g : Compatible T e E) (I : ConjugationAndKetLaws (hermitianLaws d) e E)

local notation "boundaryOps" => Boundary.HermitianData.ops (boundaryData d) he hs post
  (Boundary.HermitianData.doubleRho (boundaryData d) e (bar_reverseArrowOfTime d)) ht J

variable (closure : (Boundary.HermitianData.ops (boundaryData d) he hs post (Boundary.HermitianData.doubleRho
  (boundaryData d) e (bar_reverseArrowOfTime d)) ht J).Supertrace) (cross : closure.CrossJoining)
  (cylinderContractions : Bordisms.CylinderContractions E) (partitionFunction :
    PartitionFunction bordisms.reflection)

local notation "bordismDiagrams" => Bordisms.BordismIdentities.diagrams
  (bordismIdentities (hermitianLaws d) e T E g I closure cross cylinderContractions)

include T g I closure cross cylinderContractions

theorem existence :
    ∃ (𝒵₁ : FunctorialQFT.{max (w+1) (a+1) (j+1) l (m+1) r (u+1) (v+1) z} (boundaryOps) partitionFunction)
      (𝒯 : ∀ A, 𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace (bordisms.bar A)),
      (∀ {A D} (f : bordisms.Hom A D) (x : 𝒵₁.evolution.stateSpace A), 𝒵₁.evolution.op (J.conj f)
        (𝒯 A x) = 𝒯 D (𝒵₁.evolution.op f x)) ∧
      (∀ A (x : 𝒵₁.evolution.stateSpace A), HEq (𝒯 (bordisms.bar A) (𝒯 A x)) x) ∧
      ∀ A (x : 𝒵₁.evolution.stateSpace A), 𝒵₁.map (Boundary.twist (twistIso d) A) x = (𝒵₁.grade A).parity x :=
  Boundary.HermitianData.existence (hermitianLaws d) e T E g I closure cross cylinderContractions
    partitionFunction

variable {partitionFunction} (𝒵₁ : FunctorialQFT.{y} (Boundary.HermitianData.ops (boundaryData d) he hs post
  (Boundary.HermitianData.doubleRho (boundaryData d) e (bar_reverseArrowOfTime d)) ht J) partitionFunction)
  (𝒵₂ : FunctorialQFT.{y'} (Boundary.HermitianData.ops (boundaryData d) he hs post
    (Boundary.HermitianData.doubleRho (boundaryData d) e (bar_reverseArrowOfTime d)) ht J) partitionFunction)

theorem uniqueness :
    ∃ q : 𝒵₁.Iso 𝒵₂, ∀ A (x : 𝒵₁.evolution.stateSpace A),
      q.val (bordisms.bar A) ((bordismDiagrams).𝒯 𝒵₁ A x) = (bordismDiagrams).𝒯 𝒵₂ A (q.val A x) :=
  Boundary.HermitianData.uniqueness (hermitianLaws d) e T E g I closure cross cylinderContractions 𝒵₁ 𝒵₂

theorem invariance :
    CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
      ∀ A, (Submodule.span ℂ (Set.range (fun f : bordisms.Hom bordisms.empty A =>
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action A) :=
  Boundary.HermitianData.invariance (hermitianLaws d) e T E g I closure cross cylinderContractions 𝒵₁

/-- 𝒯̂_{Ā} 𝒯̂_A is the identity. Composing with the inverse of the
map induced by (ρ_{Ā}^∨)⁻¹ ∘ ρ_A gives fermion parity. -/
theorem 𝒯_square_and_parity (A : Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d))
    (x : 𝒵₁.evolution.stateSpace A) :
    HEq ((bordismDiagrams).𝒯 𝒵₁ (bordisms.bar A) ((bordismDiagrams).𝒯 𝒵₁ A x)) x ∧
    (𝒵₁.map ((boundaryData d).twistAt e A)).symm
      ((bordismDiagrams).𝒯 𝒵₁ (bordisms.bar A) ((bordismDiagrams).𝒯 𝒵₁ A x)) = (𝒵₁.grade A).parity x :=
  Boundary.HermitianData.𝒯_square_and_parity (hermitianLaws d) e T E g I closure cross cylinderContractions
    𝒵₁ A x

end Wormholes.PinPlus.PinC.CollarWithReflections
