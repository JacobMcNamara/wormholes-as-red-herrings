module

public import Wormholes.GermRegionFull
public import Wormholes.GermSpacetimeClosedManifolds

/-!
# Closed bordisms and diffeomorphisms preserving the global section

On the full manifold there is no loss in passing to germs. An 𝓧-isomorphism
consists precisely of a diffeomorphism that pulls the
target section back to the source section.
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

variable (X Y : Compact smoothModel) (x : Global sheaves X) (y : Global sheaves Y)

def globalPull (f : Diffeomorph smoothModel smoothModel X.val.space Y.val.space ∞) (y : Global sheaves Y) :
    Global sheaves X :=
  pullbacks.pull (Patch.global (admissibility := rule smoothModel) (i := X.val) (j := Y.val)
    (f := ⇑f) f.isLocalDiffeomorph) y

theorem whole_pull (f : Diffeomorph smoothModel smoothModel X.val.space Y.val.space ∞) :
    pullbacks.action.pull (Region.fullMap (X := spaces smoothModel) X.property Y.property f)
      (whole pullbacks Y y).xStructure =
      Pullbacks.along (sheaves := sheaves) (i := X.val) (globalPull pullbacks X Y f y) univ :=
  pullbacks.along_map (f := ⇑f) (i := X.val) (j := Y.val) f.isLocalDiffeomorph
    X.property Y.property (fun _ _ => mem_univ _) y

def wholeIso (f : Diffeomorph smoothModel smoothModel X.val.space Y.val.space ∞)
    (h : globalPull pullbacks X Y f y = x) : whole pullbacks X x ≅ whole pullbacks Y y :=
  StructuredRegion.iso (Region.fullIso (X := spaces smoothModel) X.property Y.property f)
    ((whole_pull pullbacks X Y y f).trans (congrArg (fun s => Pullbacks.along (sheaves := sheaves)
      (i := X.val) s univ) h))

theorem wholeIso_bijective : Function.Bijective
    (fun f : {f : Diffeomorph smoothModel smoothModel X.val.space Y.val.space ∞ // globalPull pullbacks X Y
      f y = x} =>
      wholeIso pullbacks X Y x y f.val f.property) := by
  constructor
  · intro f g h
    exact Subtype.ext (Region.fullMap_injective (smoothModel := smoothModel)
      (X := spaces smoothModel) X.property Y.property
      (congrArg (fun e : whole pullbacks X x ≅ whole pullbacks Y y => e.hom.val) h))
  · intro e
    obtain ⟨f,hf⟩ := Region.full_iso (smoothModel := smoothModel) (X := spaces smoothModel) X.property Y.property
      ((StructuredRegion.forget pullbacks.action).mapIso e)
    change e.hom.val = Region.fullMap (X := spaces smoothModel) X.property Y.property f at hf
    have h : globalPull pullbacks X Y f y = x := by
      apply (Pullbacks.along_univ_bijective sheaves X.val).1
      exact (whole_pull pullbacks X Y y f).symm.trans
        ((congrArg (fun a => pullbacks.action.pull a (whole pullbacks Y y).xStructure) hf.symm).trans
          e.hom.property)
    exact ⟨⟨f,h⟩,Iso.ext (StructuredRegion.hom_ext hf.symm)⟩

theorem whole_iso_iff : Nonempty (whole pullbacks X x ≅ whole pullbacks Y y) ↔
    ∃ f : Diffeomorph smoothModel smoothModel X.val.space Y.val.space ∞, globalPull pullbacks X Y f y = x := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨f,_⟩ := (wholeIso_bijective pullbacks X Y x y).2 e
    exact ⟨f.val,f.property⟩
  · rintro ⟨f,h⟩
    exact ⟨wholeIso pullbacks X Y x y f h⟩

theorem asClosed_eq_iff :
    (closedRepresentatives.{u,v,h,w,z} pullbacks hermitianData boundaryModel σ).asClosed X x =
      (closedRepresentatives pullbacks hermitianData boundaryModel σ).asClosed Y y ↔
    ∃ f : Diffeomorph smoothModel smoothModel X.val.space Y.val.space ∞, globalPull pullbacks X Y f y = x := by
  unfold Realization.ClosedRepresentatives.asClosed
  rw [closed_present_iff, ← whole_iso_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨e.iso⟩
  · rintro ⟨e⟩
    exact ⟨⟨e,𝟙 _,emptyBoundaryMaps_eq pullbacks hermitianData _ _⟩⟩

end Wormholes.Spatial.Germ.Spacetime
