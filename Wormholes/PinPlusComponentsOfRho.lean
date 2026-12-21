module

public import Wormholes.PinPlusBoundaryRho
public import Wormholes.GeometricDoubleRhoMap

/-!
# The frame components of the identity and the twist

The image of each individual leg is specified in product coordinates.
All coordinates are themselves isomorphisms of finite families of covers with orientation and normal.
The equalities below concern only the frame image.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

open Filter
open scoped Topology

open CategoryTheory TracePairingData

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry) (A : Obj)

local notation "conjugateBoundary" => bordisms.bar
local notation "dualBoundary" => hermitianStructure.dual
open PinPlus Spatial.Germ Spatial.Germ.OrientedCoverWithNormal

universe w p q n j l z

variable {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]
  {I : Type w} [Finite I] (c : I → ProductCollar.{p,q,n,j,l} V)

local notation "X" => ProductCollar.boundary c
local notation "δ" => Spatial.Boundary.twist (deckIso V) (X)

variable (F : Obj → Spatial.Boundary.{w} (OrientedCoverWithNormal.{max z n, max z n} V))
  (m : ∀ {R S}, boundaryOps.Iso R S → (F R ⟶ F S))
  (hc : ∀ {R S U} (u : boundaryOps.Iso S U) (v : boundaryOps.Iso R S), m (boundaryOps.comp u v) = m v ≫ m u)
  (e₀ : F A ⟶ ProductCollar.boundary c)
  (e₁ : F (hermitianStructure.dual (bordisms.bar A)) ⟶
    (boundaryReverseArrowOfTime V).obj ((boundaryBar V).obj (ProductCollar.boundary c)))
  (e₂ : F (bordisms.bar (bordisms.bar A)) ⟶
    (boundaryBar V).obj ((boundaryBar V).obj (ProductCollar.boundary c)))
  (e₃ : F (hermitianStructure.dual (hermitianStructure.dual (bordisms.bar (bordisms.bar A)))) ⟶
    (boundaryReverseArrowOfTime V).obj ((boundaryReverseArrowOfTime V).obj
      ((boundaryBar V).obj ((boundaryBar V).obj (ProductCollar.boundary c)))))
  (hf : m (hermitianStructure.rho A) ≫ e₁ = e₀ ≫ ProductCollar.boundaryRho c)
  (he : m (hermitianStructure.eta (bordisms.bar (bordisms.bar A))) ≫ e₃ ≫ eqToHom
    (Functor.congr_obj (boundaryReverseArrowOfTime_involutive V)
      ((boundaryBar V).obj ((boundaryBar V).obj (ProductCollar.boundary c)))) = e₂)
  (hg : m (hermitianStructure.inverseDualIso (hermitianStructure.rho (bordisms.bar A))) ≫ e₃ =
    e₁ ≫ (boundaryReverseArrowOfTime V).map (ProductCollar.boundaryRhoOnConjugate c))

include hc hf he

include hg in
theorem frame_inverseDualCompRho :
    m (hermitianStructure.inverseDualCompRho A) ≫ e₂ = e₀ ≫ (δ) ≫ boundaryDoubleConjugation (X) := by
  rw [← ProductCollar.inverseDualCompRho_eq_twist]
  exact hermitianStructure.map_inverseDualCompRho A F m hc e₀ e₁ e₂ e₃ _ _ hf he _ hg

variable (κ : boundaryOps.Iso A (bordisms.bar (bordisms.bar A)))
  (hκ : m κ ≫ e₂ = e₀ ≫ boundaryDoubleConjugation (ProductCollar.boundary c))

include hκ

include hg in
theorem frame_inverseDualCompRho_twist_iff :
    m (hermitianStructure.inverseDualCompRho A) = m (boundaryOps.comp κ (boundaryOps.twist A)) ↔
      m (boundaryOps.twist A) ≫ e₀ = e₀ ≫ (δ) := by
  rw [← cancel_mono e₂, hermitianStructure.frame_inverseDualCompRho A c F m hc e₀ e₁ e₂ e₃ hf he hg, hc,
    Category.assoc, hκ, ← Category.assoc, ← Category.assoc, cancel_mono, eq_comm]

include hg in
theorem frame_inverseDualCompRho_ne (hne : ∃ i, Nonempty (c i).Base) : hermitianStructure.inverseDualCompRho
    A ≠ κ := by
  intro h
  have hInverseDual := hermitianStructure.frame_inverseDualCompRho A c F m hc e₀ e₁ e₂ e₃ hf he hg
  rw [h, hκ, cancel_epi, ← ProductCollar.inverseDualCompRho_eq_twist,
    ← ProductCollar.doubleRho_eq_doubleConjugation] at hInverseDual
  exact ProductCollar.comparisons_ne c hne hInverseDual

theorem frame_doubleRho (commute : ∀ U, boundaryOps.Iso (conjugateBoundary (dualBoundary U))
    (dualBoundary (conjugateBoundary U)))
    (hk : m (hermitianStructure.rho (dualBoundary (conjugateBoundary A))) ≫
      m (hermitianStructure.inverseDualIso (commute (conjugateBoundary A))) ≫ e₃ =
      e₁ ≫ ProductCollar.boundaryRhoOnConjugateDual c) :
    m (hermitianStructure.doubleRho commute A) = m κ := by
  apply (cancel_mono e₂).mp
  rw [hκ, ← ProductCollar.doubleRho_eq_doubleConjugation]
  exact hermitianStructure.map_doubleRho A F m hc e₀ e₁ e₂ e₃ _ _ hf he commute _ hk

end Wormholes.Bordisms.HermitianStructure
