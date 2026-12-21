module

public import Wormholes.BoundaryConjugationLaws
public import Wormholes.FormalConjugateReconstruction

/-!
# Naturality of 𝒯̂ for all lifted boundary identifications
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms

universe u v r i a h h'

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

namespace ConjugationConvention.FormalBoundary

variable (conjugation₂ : ConjugationConvention boundaryGeometry) {partitionFunction₁ :
  PartitionFunction bordisms.reflection} (𝒵₂ : FunctorialQFT.{h} boundaryOps partitionFunction₁)
    {X Y D : FormalBoundary Obj}

open Filter Topology
variable (h : BoundaryConjugationLaws conjugation₂)
include h

theorem conjugateIso_post (u : (ops conjugation₂).Iso Y D) (f : (source boundaryGeometry).Hom X Y) :
    (conjugation conjugation₂).conj ((ops conjugation₂).post u f) =
      (ops conjugation₂).post (conjugateIso conjugation₂ u) ((conjugation conjugation₂).conj f) := by
  change boundaryOps.Iso (underlying bordisms Y) (underlying bordisms D) at u
  change bordisms.Hom (underlying bordisms X) (underlying bordisms Y) at f
  change boundaryOps.post (compare boundaryGeometry D) (boundaryOps.pre (compare boundaryGeometry X)
    (conjugation₁.conj (boundaryOps.post u f))) =
    boundaryOps.post (boundaryOps.comp (compare boundaryGeometry D)
      (boundaryOps.comp (conjugation₂.ketLaws.iso u) (boundaryGeometry.action.inv (compare boundaryGeometry Y))))
      (boundaryOps.post (compare boundaryGeometry Y) (boundaryOps.pre (compare boundaryGeometry X)
        (conjugation₁.conj f)))
  erw [h.post, ← boundaryGeometry.action.post_pre, boundaryGeometry.action.comp (compare boundaryGeometry D),
    boundaryGeometry.action.comp (conjugation₂.ketLaws.iso u), boundaryGeometry.action.post_inv_post]
  rfl

theorem conjugateIso_on_cylinders (u : (ops conjugation₂).Iso X Y) :
    ConjugateOnCylinders u (conjugateIso conjugation₂ u) := by
  intro t ht'
  change (conjugation conjugation₂).conj ((ops conjugation₂).post u ((collars boundaryGeometry).cyl X t)) =
    (ops conjugation₂).post (conjugateIso conjugation₂ u) ((collars boundaryGeometry).cyl X.bar t)
  erw [conjugateIso_post conjugation₂ h, Cylinders.cyl_pos _ _ _ ht', (conjugation conjugation₂).cylinder,
    Cylinders.cyl_pos _ _ _ ht']
  rfl

theorem 𝒯_boundary {partitionFunction₂ : PartitionFunction (source boundaryGeometry).reflection}
    (𝒵₁ : FunctorialQFT.{h} (ops conjugation₂) partitionFunction₂) (u : (ops conjugation₂).Iso X Y)
      (x : 𝒵₁.evolution.stateSpace X) :
    𝒯 conjugation₂ 𝒵₁ Y (𝒵₁.map u x) = 𝒵₁.map (conjugateIso conjugation₂ u) (𝒯 conjugation₂ 𝒵₁ X x) := by
    have h₁ := (𝒯 conjugation₂ 𝒵₁ Y).continuous.continuousAt.tendsto.comp
      ((𝒵₁.map u).continuous.continuousAt.tendsto.comp (𝒵₁.evolution.nondegenerate X x))
    have h₂ := (𝒵₁.map (conjugateIso conjugation₂ u)).continuous.continuousAt.tendsto.comp
      (𝒵₁.evolution.nondegenerate X.bar (𝒯 conjugation₂ 𝒵₁ X x))
    apply tendsto_nhds_unique h₁
    apply h₂.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    change 𝒵₁.map (conjugateIso conjugation₂ u) (𝒵₁.evolution.op ((collars boundaryGeometry).cyl X.bar t)
      (𝒯 conjugation₂ 𝒵₁ X x)) =
      𝒯 conjugation₂ 𝒵₁ Y (𝒵₁.map u (𝒵₁.evolution.op ((collars boundaryGeometry).cyl X t) x))
    erw [← 𝒵₁.post, ← 𝒵₁.post, ← conjugateIso_on_cylinders conjugation₂ h u t ht', 𝒯_natural]

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
