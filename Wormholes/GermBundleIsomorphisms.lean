module

public import Wormholes.GermBundleClosedManifolds
public import Wormholes.GermBundleMap

/-!
# Isomorphisms of closed 𝓧-manifolds carrying a discrete principal bundle

An isomorphism is an 𝓧-preserving diffeomorphism together with an
equivariant homeomorphism of total spaces covering that diffeomorphism.
We compare this description with isomorphisms of the corresponding
regions.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Filter
open scoped Topology

open Set CategoryTheory Outward
open scoped Manifold ContDiff
open Spacetime (spaces rule Compact)

universe u v h w z t
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} (pullbacks : Pullbacks (rule smoothModel)
    sheaves)
  {G : Type t} [Group G] {N : Type*} [Groupoid N] {Φ : N ⥤ RegionWithBundle pullbacks.action G}
  (hermitianData : Boundary.HermitianData N) (boundaryModel : Set ModelSpace) (σ : ∀ i : N,
    Sides (Φ.obj i).base.region.carrier)

variable (X Y : Compact smoothModel) (x : Global pullbacks G X) (y : Global pullbacks G Y)

structure BundleIso where
  diff : Diffeomorph smoothModel smoothModel X.val.space Y.val.space ∞
  preserve : Spacetime.globalPull pullbacks X Y diff y.1 = x.1
  total : x.2.Total ≃ₜ y.2.Total
  covers : ∀ p, (total p).base.val = diff p.base.val
  equivariant : ∀ p g, total ⟨p.base,p.coord * g⟩ = ⟨(total p).base,(total p).coord * g⟩

theorem whole_point (f : Diffeomorph smoothModel smoothModel X.val.space Y.val.space ∞)
    (h : Spacetime.globalPull pullbacks X Y f y.1 = x.1) (p : (Spacetime.whole pullbacks X x.1).region.carrier) :
    (Region.point (Spacetime.wholeIso pullbacks X Y x.1 y.1 f h).hom.val p).val = f p.val :=
  Region.fullFun_fullMap (X := spaces smoothModel) X.property Y.property f p.val

namespace BundleIso

variable {pullbacks X Y x y} (c : BundleIso pullbacks X Y x y)

def baseIso : (whole pullbacks X x).base ≅ (whole pullbacks Y y).base :=
  Spacetime.wholeIso pullbacks X Y x.1 y.1 c.diff c.preserve

theorem realization : ∃! e : whole pullbacks X x ≅ whole pullbacks Y y,
    e.hom.down = c.baseIso.hom ∧ totalHomeomorph e = c.total :=
  existsUnique_totalHomeomorph c.baseIso c.total (fun p =>
    Subtype.ext ((c.covers p).trans (whole_point pullbacks X Y x y c.diff c.preserve p.base).symm))
      c.equivariant

def toIso : whole pullbacks X x ≅ whole pullbacks Y y := c.realization.exists.choose

theorem toIso_down : c.toIso.hom.down = c.baseIso.hom := c.realization.exists.choose_spec.1

theorem toIso_total : totalHomeomorph c.toIso = c.total := c.realization.exists.choose_spec.2

theorem ext {a b : BundleIso pullbacks X Y x y} (h : a.diff = b.diff) (e : a.total = b.total) : a = b := by
  cases a
  cases b
  congr

end BundleIso

theorem change_bijective : Function.Bijective
    (BundleIso.toIso : BundleIso pullbacks X Y x y → (whole pullbacks X x ≅ whole pullbacks Y y)) := by
  constructor
  · intro a b he
    apply BundleIso.ext
    · refine congrArg Subtype.val ((Spacetime.wholeIso_bijective pullbacks X Y x.1 y.1).1
        (a₁ := ⟨a.diff,a.preserve⟩) (a₂ := ⟨b.diff,b.preserve⟩) ?_)
      apply Iso.ext
      exact a.toIso_down.symm.trans ((congrArg (fun e : whole pullbacks X x ≅ whole pullbacks Y y =>
        e.hom.down) he).trans b.toIso_down)
    · rw [← a.toIso_total,← b.toIso_total,he]
  · intro e
    obtain ⟨f,hf⟩ := (Spacetime.wholeIso_bijective pullbacks X Y x.1 y.1).2
      ((forget pullbacks.action G).mapIso e)
    have hd : (Spacetime.wholeIso pullbacks X Y x.1 y.1 f.val f.property).hom = e.hom.down :=
      congrArg Iso.hom hf
    have hv (p : x.2.Total) : (totalHomeomorph e p).base.val = f.val p.base.val := by
      have hp := whole_point pullbacks X Y x y f.val f.property p.base
      rw [hd] at hp
      exact hp
    let c : BundleIso pullbacks X Y x y :=
      ⟨f.val,f.property,totalHomeomorph e,hv,totalHomeomorph_equivariant e⟩
    exact ⟨c,c.realization.unique c.realization.exists.choose_spec ⟨hd.symm,rfl⟩⟩

theorem change_iff :
    (closedRepresentatives.{u,v,h,w,z,t} pullbacks hermitianData boundaryModel σ).asClosed X x =
      (closedRepresentatives pullbacks hermitianData boundaryModel σ).asClosed Y y ↔
      Nonempty (BundleIso pullbacks X Y x y) := by
  rw [asClosed_eq_iff]
  exact (Equiv.ofBijective _ (change_bijective pullbacks X Y x y)).nonempty_congr.symm

end Wormholes.Spatial.Germ.RegionWithBundle
