module

public import Wormholes.BUFusionGram

/-!
# A dense subspace of the ρ-sector Hilbert space of X ⊔ Y (8.14)

Take x : μ ⟶ X, y : ν ⟶ Y and z : ρ ⟶ μ ⊔ ν in the fusion space
𝒱_{μν}^ρ. The vectors (x ⊔ y) ∘ z span a dense subspace of
⟨⟨ρ|X ⊔ Y⟩⟩. Normality of the tensor product allows arbitrary
objects X and Y.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (symmetricLaws : boundaryOps.SymmetricLaws) (sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local notation "μ[" i "]" => sector sectors i

attribute [local irreducible] tensor tensorMap

variable {X Y V : CBU.{w} bordisms partitionFunction traceFolds}

theorem tensor_sector_ext {f g : X ⊠ Y ⟶ V}
    (h : ∀ i j (x : μ[i] ⟶ X) (y : μ[j] ⟶ Y), (x ⊠ₘ y) ≫ f = (x ⊠ₘ y) ≫ g) :
    f = g := by
  obtain ⟨d⟩ := atomic cylinders X
  obtain ⟨e⟩ := atomic cylinders Y
  apply d.tensor_ext_all symmetricLaws e
  intro a b
  obtain ⟨i,u,_⟩ := sector_covers_minimal.{w} sectors a.val.obj a.val.minimal
  obtain ⟨j,v,_⟩ := sector_covers_minimal.{w} sectors b.val.obj b.val.minimal
  have t := congrArg (fun z => (u.inv ⊠ₘ v.inv) ≫ z)
    (h i j (u.hom ≫ a.val.inclusion) (v.hom ≫ b.val.inclusion))
  simpa only [← Category.assoc, ← tensorMap_comp, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.id_comp] using t

private theorem test_post {k : sectors.Index} (t : μ[k] ⟶ V) (a : X ⟶ V)
    (h : ∀ z : μ[k] ⟶ X, sectorGram (sector_simple sectors cylinders k) (z ≫ a) t = 0) :
    a ≫ dagger t = 0 := by
  let z := t ≫ dagger a
  have hzero : z ≫ dagger z = 0 := by
    have ht := sectorGram_spec (sector_simple sectors cylinders k) (z ≫ a) t
    rw [h,zero_smul,dagger_comp,← Category.assoc] at ht
    exact ht
  have hz : z = 0 := by
    have hn := cstar_identity z
    rw [hzero,norm_zero] at hn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm)
  have ht := congrArg dagger hz
  rw [show z = t ≫ dagger a from rfl, dagger_comp, dagger_dagger, dagger_zero] at ht
  exact ht

theorem fuse_detect {k : sectors.Index} (t : sectorHilbert sectors cylinders k (X ⊠ Y))
    (h : ∀ i j (x : sectorHilbert sectors cylinders i X) (y : sectorHilbert sectors cylinders j Y)
      (z : fusionSpace.{w} symmetricLaws sectors i j k), inner ℂ (fuse symmetricLaws sectors x y z) t = 0) :
    t = 0 := by
  have ht : (dagger (X := μ[k]) (Y := X ⊠ Y) t) = 0 := by
    apply tensor_sector_ext symmetricLaws sectors
    intro i j x y
    rw [Limits.comp_zero]
    exact test_post (cylinders := cylinders) sectors (k := k) t (x ⊠ₘ y) (h i j x y)
  exact (dagger_dagger (X := μ[k]) (Y := X ⊠ Y) t).symm.trans
    ((congrArg dagger ht).trans (dagger_zero _ _))

/-- The algebraic products span densely even when the sum over pairs
of sectors is infinite. -/
theorem fuse_dense (X Y : CBU.{w} bordisms partitionFunction traceFolds) (k : sectors.Index) :
    (Submodule.span ℂ (Set.range (fun d : Σ a : sectors.Index × sectors.Index,
      (sectorHilbert sectors cylinders a.1 X × sectorHilbert sectors cylinders a.2 Y) × fusionSpace.{w}
        symmetricLaws sectors a.1 a.2 k =>
      fuse symmetricLaws sectors d.2.1.1 d.2.1.2 d.2.2))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.orthogonal_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro t ht
  apply fuse_detect symmetricLaws sectors (X := X) (Y := Y) (k := k) t
  intro i j x y z
  refine Submodule.inner_right_of_mem_orthogonal ?_ ht
  exact Submodule.subset_span ⟨⟨(i,j),(x,y),z⟩, rfl⟩

end Wormholes.TracePairingData.CBU
