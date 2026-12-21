module

public import Wormholes.PinPlusComponentsOfRho
public import Wormholes.BUAntiunitarySquareTest

/-!
# The remaining automorphism acts trivially on the product frame data

This test only uses a map preserving composition. The conclusion in
the full source follows if it detects automorphisms at this one object.
For the reconstructed square it suffices that the kernel fix the
positive cylinder kets. Neither condition is presumed for general
sources with extra fields.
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

open TracePairingData.CBU

variable (h : A = bordisms.bar (bordisms.bar A))
  (hu : m (identityAlong boundaryOps h) ≫ e₂ = e₀ ≫ boundaryDoubleConjugation (ProductCollar.boundary c))
  (hz : m (boundaryOps.twist A) ≫ e₀ =
    e₀ ≫ Spatial.Boundary.twist (deckIso V) (ProductCollar.boundary c))

include hg hu

theorem frame_𝒯SquareIso_iff :
    m (hermitianStructure.𝒯SquareIso A h) = 𝟙 (F A) ↔ m (boundaryOps.twist A) ≫ e₀ = e₀ ≫ (δ) :=
  (hermitianStructure.map_𝒯SquareIso_eq_ident_iff A h F m hc).trans
    (hermitianStructure.frame_inverseDualCompRho_twist_iff A c F m hc e₀ e₁ e₂ e₃ hf he hg _ hu)

include hz

theorem frame_𝒯SquareIso :
    m (hermitianStructure.𝒯SquareIso A h) = 𝟙 (F A) :=
  (hermitianStructure.frame_𝒯SquareIso_iff A c F m hc e₀ e₁ e₂ e₃ hf he hg h hu).mpr hz

theorem 𝒯SquareIso_eq_of_frame_faithful
    (hi : Function.Injective (m (R := A) (S := A))) :
    hermitianStructure.𝒯SquareIso A h = boundaryOps.ident A := by
  apply hi
  rw [hermitianStructure.frame_𝒯SquareIso A c F m hc e₀ e₁ e₂ e₃ hf he hg h hu hz]
  apply (cancel_mono (m (boundaryOps.ident A))).mp
  rw [← hc, boundaryGeometry.carrier.ident_comp, Category.id_comp]

universe d
variable (Y : Diagrams boundaryGeometry) {partitionFunction : PartitionFunction bordisms.reflection}
  {traceFolds : bordisms.tracePairingData.TraceFolds}
  (sectors : SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (T : Y.laws.TensoratorMatrices sectors) (hT : T ∈ Y.laws.coherentTensorators sectors
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯
local notation "𝒯̂" => extended𝒯 Y.laws boundaryGeometry sectors T hT

theorem extended𝒯_square_eq_id_of_frame_kernel
    (hker : ∀ v : boundaryOps.Iso A A, m v = 𝟙 (F A) → ∀ s, 0 < s →
      bordisms.tracePairingData.ket partitionFunction (boundaryOps.post v (cylinders.cyl A s)) =
        bordisms.tracePairingData.ket partitionFunction (cylinders.cyl A s)) :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{d}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (conjugateBoundary A)
        (𝒯̂ A x)) x :=
  (hermitianStructure.extended𝒯_square_eq_id_iff_𝒯SquareIso.{u,v,r,i,a,d} A h Y sectors T hT).mpr
    (hker _ (hermitianStructure.frame_𝒯SquareIso A c F m hc e₀ e₁ e₂ e₃ hf he hg h hu hz))

theorem extended𝒯_square_eq_id_of_frame_faithful
    (hi : Function.Injective (m (R := A) (S := A))) :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{d}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (conjugateBoundary A)
        (𝒯̂ A x)) x := by
  refine (hermitianStructure.extended𝒯_square_eq_id_iff_𝒯SquareIso.{u,v,r,i,a,d} A h Y sectors T hT).mpr ?_
  intro s _
  erw [hermitianStructure.𝒯SquareIso_eq_of_frame_faithful A c F m hc e₀ e₁ e₂ e₃ hf he hg h hu hz hi,
    boundaryGeometry.action.ident]

end Wormholes.Bordisms.HermitianStructure
