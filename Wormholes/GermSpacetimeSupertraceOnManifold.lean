module

public import Wormholes.GermSpacetimeClosedManifolds
public import Wormholes.GermSpacetimeSupertrace

/-!
# The super-trace on a specified closed manifold

A global 𝓧-structure on the given manifold represents the super-trace
of f ∶ A → A precisely when this 𝓧-manifold has the universal property
of gluing the two copies of A directly, as in (3.27).
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
open SectionGerm Outward
universe z
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} (pullbacks :
  Pullbacks (rule smoothModel) sheaves)
  {N : Type*} [Groupoid N] {Φ : N ⥤ StructuredRegion pullbacks.action}
  (hermitianData : Boundary.HermitianData N) (boundaryModel : Set ModelSpace) (σ : ∀ i : N,
    Sides (Φ.obj i).region.carrier)

open Outward.ComponentMaps
variable (forgetArrow : ForgetArrowOfTime hermitianData Φ) (X : Compact smoothModel) (x : Global sheaves X)

theorem represents_asClosed :
    (outgoingRegions.{u,v,h,w,z} boundaryModel σ).realization.Represents forgetArrow ((closedRepresentatives
      pullbacks hermitianData boundaryModel σ).asClosed X x)
      (nil Φ (whole pullbacks X x)) (nil Φ (whole pullbacks X x)) := by
  refine ⟨(closedRepresentatives pullbacks hermitianData boundaryModel σ).region X x,(closedRepresentatives
    pullbacks hermitianData boundaryModel σ).boundaryIso X x,Iso.refl _,rfl,?_⟩
  exact emptyBoundaryMaps_eq pullbacks hermitianData _ _

variable {A : Boundary.{z} N} {U : StructuredRegion pullbacks.action}
  {a b : ComponentMaps Φ A U} {f : BordismIsoClass (outgoingRegions boundaryModel σ).restriction hermitianData
    A A}

theorem isSupertrace_global_iff (hf : (outgoingRegions boundaryModel σ).realization.Represents forgetArrow
    f a b) :
    (outgoingRegions boundaryModel σ).realization.IsSupertrace forgetArrow f ((closedRepresentatives pullbacks
      hermitianData boundaryModel σ).asClosed X x) ↔
      ∃ m : U ⟶ whole pullbacks X x, post Φ a m = post Φ b m ∧
        ∀ {V : StructuredRegion pullbacks.action} (l : U ⟶ V), post Φ a l = post Φ b l →
          ∃! r : whole pullbacks X x ⟶ V, m ≫ r = l := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := h.on_boundaryMaps hf
    obtain ⟨e,_,_⟩ := hp.compare (represents_asClosed pullbacks hermitianData boundaryModel σ forgetArrow X x)
    refine ⟨p.map ≫ e.hom,p.comm e.hom,?_⟩
    intro V l hl
    obtain ⟨v,hv,hu⟩ := p.universal l hl
    refine ⟨e.inv ≫ v,by dsimp only; rw [Category.assoc,Iso.hom_inv_id_assoc,hv],?_⟩
    intro w hw
    rw [Category.assoc] at hw
    rw [← hu (e.hom ≫ w) hw,Iso.inv_hom_id_assoc]
  · rintro ⟨m,he,hu⟩
    exact ⟨U,a,b,⟨whole pullbacks X x,m,he,hu⟩,hf,represents_asClosed pullbacks hermitianData boundaryModel
      σ forgetArrow X x⟩

end Wormholes.Spatial.Germ.Spacetime
