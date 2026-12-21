module

public import Wormholes.BUSectorDetection

/-!
# Maximal orthogonal collections of geometric sectors

The collection consists of actual isometries from one-boundary minimal
images. A maximal collection has no proper self-adjoint upper support,
since a nonzero remainder is detected by another image of a minimal projector.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X : CBU.{w} bordisms partitionFunction traceFolds}

/-- An isometry i ∶ μ → X, with μ presented as the image of a minimal
projector. Isometric copies of the same sector can occur more than once. -/
structure SectorIn (X : CBU.{w} bordisms partitionFunction traceFolds) where
  obj : ProjectorImage bordisms partitionFunction traceFolds
  minimal : obj.IsMinimal
  inclusion : ofProjector.{w} obj ⟶ X
  isometry : inclusion ≫ dagger inclusion = 𝟙 (ofProjector.{w} obj)

namespace SectorIn

def orthogonal (u v : SectorIn X) : Prop := u.inclusion ≫ dagger v.inclusion = 0

theorem orthogonal.symm {u v : SectorIn X} (h : u.orthogonal v) : v.orthogonal u := by
  unfold orthogonal at *
  simpa only [dagger_comp, dagger_dagger, dagger_zero] using congrArg dagger h

def range (u : SectorIn X) : X ⟶ X := dagger u.inclusion ≫ u.inclusion

theorem fixed (u : SectorIn X) : u.inclusion ≫ u.range = u.inclusion := by
  rw [range, ← Category.assoc, u.isometry, Category.id_comp]

theorem idempotent (u : SectorIn X) : u.range ≫ u.range = u.range := by
  change (dagger u.inclusion ≫ u.inclusion) ≫ u.range = _
  rw [Category.assoc, fixed]
  rfl

theorem self (u : SectorIn X) : dagger u.range = u.range := by
  rw [range, dagger_comp, dagger_dagger]

theorem orthogonal.range_comp {u v : SectorIn X} (h : u.orthogonal v) :
    u.range ≫ v.range = 0 := by
  unfold orthogonal at h
  rw [range, range, Category.assoc, ← Category.assoc u.inclusion, h]
  simp

variable (cylinders : bordisms.CylinderSemigroup)
include cylinders

theorem not_orthogonal_self (u : SectorIn X) : ¬ u.orthogonal u := by
  intro h
  exact (sector_of_minimal.{w} cylinders u.obj u.minimal).1 (u.isometry.symm.trans h)

/-- Zorn's lemma for genuine sector embeddings. The empty family is allowed. -/
theorem maximal (X : CBU.{w} bordisms partitionFunction traceFolds) :
    ∃ s : Set (SectorIn X), s.Pairwise orthogonal ∧
      ∀ u : SectorIn X, (∀ v ∈ s, v.orthogonal u) → False := by
  let families : Set (Set (SectorIn X)) := {s | s.Pairwise orthogonal}
  have bound : ∀ c ⊆ families, IsChain (· ⊆ ·) c → ∃ u ∈ families, ∀ s ∈ c, s ⊆ u := by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    exact (Set.pairwise_sUnion hchain.directedOn).mpr fun _ hs => hc hs
  obtain ⟨s, hs, hmax⟩ := zorn_subset families bound
  refine ⟨s, hs, ?_⟩
  intro u h
  have hs' : s.Pairwise orthogonal := hs
  have hin : insert u s ∈ families :=
    hs'.insert fun v hv _ => ⟨(h v hv).symm, h v hv⟩
  have hsub : insert u s ⊆ s := hmax hin (Set.subset_insert u s)
  exact not_orthogonal_self cylinders u (h u (hsub (Set.mem_insert u s)))

/-- A maximal family exhausts every self-adjoint upper support. -/
theorem total {s : Set (SectorIn X)}
    (hmax : ∀ u : SectorIn X, (∀ v ∈ s, v.orthogonal u) → False)
    (q : X ⟶ X) (hsa : dagger q = q) (hub : ∀ v ∈ s, v.range ≫ q = v.range) :
    q = 𝟙 X := by
  by_contra hn
  have hr : 𝟙 X - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  obtain ⟨A,hA,g,hg⟩ := detected_by_sector cylinders hr
  obtain ⟨c,_,hi⟩ := (sector_of_minimal.{w} cylinders A hA).normalize hg
  let u : SectorIn X := ⟨A,hA,c • (g ≫ (𝟙 X - q)),hi⟩
  apply hmax u
  intro v hv
  have hfix : v.inclusion ≫ q = v.inclusion := by
    calc
      _ = (v.inclusion ≫ v.range) ≫ q := by rw [fixed]
      _ = _ := by rw [Category.assoc, hub v hv, fixed]
  have hsub : dagger (𝟙 X - q) = 𝟙 X - q := by
    change (daggerEquiv X X) (𝟙 X - q) = _
    rw [map_sub]
    exact congrArg₂ (· - ·) (dagger_id X) hsa
  change v.inclusion ≫ dagger (c • (g ≫ (𝟙 X - q))) = 0
  rw [dagger_smul, dagger_comp, hsub, Linear.comp_smul, ← Category.assoc,
    Preadditive.comp_sub, Category.comp_id, hfix, sub_self]
  simp

end SectorIn
end Wormholes.TracePairingData.CBU
