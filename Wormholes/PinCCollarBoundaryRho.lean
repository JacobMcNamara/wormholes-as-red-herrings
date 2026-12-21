module

public import Wormholes.PinCCollarRhoComposites
public import Wormholes.SpatialDoubleRho

/-!
# The equations for ρ on a finite family of Pinᶜ collars

The Hermitian structure, the action of reversal of the arrow of time
on isomorphisms and the twist are given on each member of the family.
Here we take their disjoint union.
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

attribute [instance] Collar.normedE Collar.spaceE Collar.normedA
  Collar.spaceA Collar.topologyH Collar.topologyM Collar.charted

variable {d : Axis L} {A B C D : CollarWithReflections.{r,l,u,v,m,j,a} V b d}

open Wormholes.Spatial

universe w

def boundaryData (d : Axis L) :
    Boundary.HermitianData (CollarWithReflections.{r,l,u,v,m,j,a} V b d) where
  bar := bar d
  reverseArrowOfTime := reverseArrowOfTime d
  twistIso := twistIso d
  rho := hermitianIso d
  bar_sq := bar_involutive d
  reverseArrowOfTime_sq := reverseArrowOfTime_involutive d
  inverseDualCompRho_eq_twist := hermitianIso_dual

local notation "H" => boundaryData (V := V) (b := b) d

theorem component_doubleRho (d : Axis L) :
    (boundaryData.{r,l,u,v,m,j,a} (V := V) (b := b) d).DoubleRhoIsIdentity (bar_reverseArrowOfTime d) :=
  fun X => X.doubleRho_eq_id

variable {barObj : Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d) → Boundary.{w} (CollarWithReflections V b d)}
  (e : barObj = (Boundary.map (bar d)).obj) (X : Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d))

theorem family_doubleRho :
    (H).doubleRho e (bar_reverseArrowOfTime d) X = eqToHom ((H).bar_sq_at e X) :=
  (H).doubleRho_eq_id e (bar_reverseArrowOfTime d) (component_doubleRho d) X

theorem family_inverseDualCompRho :
    (H).twistAt e X = Boundary.twist (twistIso d) X ≫ (H).doubleRho e (bar_reverseArrowOfTime d) X :=
  (H).twistAt_eq_twist_doubleRho e (bar_reverseArrowOfTime d) (component_doubleRho d) X

theorem family_ratio (p : X ⟶ X) :
    (H).twistAt e X = p ≫ (H).doubleRho e (bar_reverseArrowOfTime d) X ↔ p = Boundary.twist (twistIso d) X :=
  (H).comparison_ratio e (bar_reverseArrowOfTime d) (component_doubleRho d) X p

theorem family_twistAt_unique (k : X ⟶ barObj (barObj X)) :
    (H).rhoAt e X ≫ (H).inverseDualIso ((H).rhoAt e (barObj X)) = k ≫ (H).eta (barObj (barObj X)) ↔
      Boundary.twist (twistIso d) X ≫ (H).doubleRho e (bar_reverseArrowOfTime d) X = k := by
  rw [← family_inverseDualCompRho e X]
  exact (H).twistAt_unique e X k

end Wormholes.PinPlus.PinC.CollarWithReflections
