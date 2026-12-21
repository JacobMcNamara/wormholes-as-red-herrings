module

public import Wormholes.PinCCollarBoundaryRho
public import Wormholes.SpatialHermitianEquations
public import Wormholes.SpatialHermitianFamily

/-!
# The equations of Appendix A for the bundle with its 𝓧-structure

Conjugation and reversal of the arrow of time preserve the deck
transformation. The Hermitian structures are the reflections of the
given bundle. Inserting k : A ⟶ Ā̄ into the equations of v1 as
in `HermitianData.Equations` determines k uniquely. Taking k to be
the identification A = Ā̄ works precisely when θ_A is trivial.
The same holds for finite disjoint unions.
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

theorem bar_twist (A : CollarWithReflections V b d) :
    (bar d).map A.twist = A.conjugate.twist := by
  apply hom_ext
  intro x
  exact (twist_apply (X := A.collar) x).trans (twist_apply (X := A.conjugate.collar) x).symm

theorem reverseArrowOfTime_twist (A : CollarWithReflections V b d) :
    (reverseArrowOfTime d).map A.twist = A.reversed.twist := by
  apply hom_ext
  intro x
  exact (twist_apply (X := A.collar) x).trans (twist_apply (X := A.reversed.collar) x).symm

theorem hermitianLaws (d : Axis L) :
    (boundaryData.{r,l,u,v,m,j,a} (V := V) (b := b) d).HermitianLaws where
  comm := bar_reverseArrowOfTime d
  doubleRho_id := component_doubleRho d
  square := twist_square
  reverseArrowOfTime_twist := reverseArrowOfTime_twist
  bar_twist := bar_twist

local notation "H" => boundaryData (V := V) (b := b) d

theorem appendix_iff (A : CollarWithReflections V b d) (k : A ⟶ A.conjugate.conjugate) :
    (H).Equations (hermitianLaws d) A k ↔ A.inverseDualCompRho = k := by
  rw [inverseDualCompRho_eq_twist]
  exact (H).equations_iff (hermitianLaws d) A k

theorem appendix_doubleConjugation (A : CollarWithReflections V b d) :
    (H).Equations (hermitianLaws d) A A.doubleConjugation ↔ A.twist = 𝟙 A :=
  (H).equations_bar_sq_iff (hermitianLaws d) A

variable (X : Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d))

theorem family_appendix_iff
    (k : X ⟶ (Boundary.map (bar d)).obj ((Boundary.map (bar d)).obj X)) :
    (H).onFamily.Equations ((H).family_laws (hermitianLaws d)) X k ↔ (H).twistAt rfl X = k := by
  rw [← (H).onFamily_twistOnComponent X]
  exact (H).onFamily.equations_iff ((H).family_laws (hermitianLaws d)) X k

theorem family_appendix :
    (H).onFamily.Equations ((H).family_laws (hermitianLaws d)) X ((H).twistAt rfl X) :=
  (family_appendix_iff X _).mpr rfl

theorem family_appendix_doubleConjugation :
    (H).onFamily.Equations ((H).family_laws (hermitianLaws d)) X
      (eqToHom ((H).bar_sq_at rfl X)) ↔ ∀ i, (X.piece i).twist = 𝟙 (X.piece i) := by
  refine ((H).onFamily.equations_bar_sq_iff ((H).family_laws (hermitianLaws d)) X).trans ?_
  change Boundary.twist (twistIso d) (Boundary.family X.piece) =
    Boundary.ident (Boundary.family X.piece) ↔ _
  rw [← Boundary.pointwise_twist, ← Boundary.pointwise_id, Boundary.pointwise_eq_iff]
  rfl

end Wormholes.PinPlus.PinC.CollarWithReflections
