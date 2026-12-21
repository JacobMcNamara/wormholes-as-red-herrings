module

public import Wormholes.PinPlusGaugeRho
public import Wormholes.SpatialBoundaryPointwise

/-!
# Pin⁺ lifts of frames and an independent covering on each component

The covering and the Pin⁺ bundle with its Hermitian structure can
vary with the component. The same permutation acts on both families.
The twist exchanges the two lifts of an orthonormal frame and acts
trivially on the independent covering.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.GaugeCollar

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial
open Wormholes.Spatial.Germ
open Boundary (family pointwise)

universe w

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]
  {I : Type w} [Finite I] (c : I → GaugeCollar V)

local notation "X" => (fun i => label (c i))
local notation "Y" => (fun i => FrameAndGaugeCovers.reversed (FrameAndGaugeCovers.conjugate (label (c i))))
local notation "Z" => (fun i => FrameAndGaugeCovers.conjugate (FrameAndGaugeCovers.conjugate (label (c i))))
local notation "T" => (fun i => FrameAndGaugeCovers.reversed (FrameAndGaugeCovers.reversed ((Z) i)))
local notation "reverseArrowOfTime" => FrameAndGaugeCovers.reverseArrowOfTime V

def boundaryRho : family (X) ⟶ family (Y) :=
  pointwise (X) (Y) (fun i => (c i).rho)

def boundaryRhoBarDual : family (Y) ⟶ family (T) :=
  pointwise (Y) (T) (fun i => (c i).rhoOnConjugateDual)

def boundaryInverseDualRhoBar : family (Y) ⟶ family (T) :=
  pointwise (Y) (T) (fun i => (reverseArrowOfTime).map (c i).rhoOnConjugate)

theorem twoReversals : family (T) = family (Z) :=
  congrArg Boundary.family (funext (fun i => ((Z) i).reversed_twice))

theorem twoConjugations : family (X) = family (Z) :=
  congrArg Boundary.family (funext (fun i => ((X) i).conjugate_twice.symm))

theorem comparison_pointwise
    (l : ∀ i, (Y) i ⟶ (T) i) :
    boundaryRho c ≫ pointwise (Y) (T) l ≫ eqToHom (twoReversals c) =
      pointwise (X) (Z) (fun i => FrameAndGaugeCovers.comparison (c i).rho (l i)) := by
  have he : (show family (T) ⟶ family (Z) from
      pointwise (T) (Z) (fun i => eqToHom ((Z) i).reversed_twice)) =
      eqToHom (twoReversals c) :=
    Boundary.pointwise_eqToHom (T) (Z) (fun i => ((Z) i).reversed_twice)
  rw [← he]
  exact (congrArg (fun f : family (Y) ⟶ family (Z) => boundaryRho c ≫ f)
    (Boundary.pointwise_trans (Y) (T) (Z) l (fun i => eqToHom ((Z) i).reversed_twice))).trans
    (Boundary.pointwise_trans (X) (Y) (Z) (fun i => (c i).rho)
      (fun i => l i ≫ eqToHom ((Z) i).reversed_twice))

theorem family_doubleRho :
    boundaryRho c ≫ boundaryRhoBarDual c ≫ eqToHom (twoReversals c) =
      eqToHom (twoConjugations c) := by
  refine (comparison_pointwise c (fun i => (c i).rhoOnConjugateDual)).trans ?_
  refine ((Boundary.pointwise_eq_iff (X) (Z) _
    (fun i => ((X) i).doubleConjugation)).mpr (fun i => (c i).doubleRho_eq_doubleConjugation)).trans ?_
  exact Boundary.pointwise_eqToHom (X) (Z) (fun i => ((X) i).conjugate_twice.symm)

theorem family_inverseDualCompRho :
    boundaryRho c ≫ boundaryInverseDualRhoBar c ≫ eqToHom (twoReversals c) =
      Boundary.twist (FrameAndGaugeCovers.deckIso V) (family (X)) ≫ eqToHom (twoConjugations c) := by
  refine (comparison_pointwise c (fun i => (reverseArrowOfTime).map (c i).rhoOnConjugate)).trans ?_
  refine ((Boundary.pointwise_eq_iff (X) (Z) _
    (fun i => ((X) i).interchange ≫ ((X) i).doubleConjugation)).mpr
      (fun i => (c i).inverseDualCompRho_eq_twist)).trans ?_
  have he : (show family (X) ⟶ family (Z) from pointwise (X) (Z)
      (fun i => ((X) i).doubleConjugation)) = eqToHom (twoConjugations c) :=
    Boundary.pointwise_eqToHom (X) (Z) (fun i => ((X) i).conjugate_twice.symm)
  rw [← Boundary.pointwise_twist (X) (FrameAndGaugeCovers.deckIso V), ← he]
  exact (Boundary.pointwise_trans (X) (X) (Z) (fun i => ((X) i).interchange)
    (fun i => ((X) i).doubleConjugation)).symm

end Wormholes.PinPlus.GaugeCollar
