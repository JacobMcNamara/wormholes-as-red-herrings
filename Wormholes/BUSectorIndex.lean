module

public import Wormholes.BUAtomic
public import Wormholes.HartleHawkingSector

/-!
# Summing over μ and the Hartle–Hawking object

The image in 𝒞_BU of each representative is simple. Conversely, the
decomposition of a simple object has a summand isomorphic to it.
Thus the representatives supply exactly the index set in (7.54).
The empty manifold ∅ gives the distinguished μ-sector of (7.59).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

/-- The sector μ ∈ 𝒞_BU represented by `sectors.rep i`. -/
abbrev sector (i : sectors.Index) : CBU.{w} bordisms partitionFunction traceFolds := imageEmbedding.obj
    (sectors.rep i)

include cylinders in
theorem sector_simple (i : sectors.Index) : IsSector (sector.{w} sectors i) :=
  sector_of_minimal cylinders _ (sectors.minimal i)

theorem sector_orthogonal {i j : sectors.Index} (h : i ≠ j) (f : sector.{w} sectors i ⟶ sector sectors j) :
    f = 0 := by
  let e := imageHomEquiv.{w} (sectors.rep i) (sectors.rep j)
  obtain ⟨g,hg⟩ := e.surjective f
  exact hg.symm.trans ((congrArg e (sectors.separate i j h g)).trans (map_zero e))

theorem sector_covers_minimal (U : ProjectorImage bordisms partitionFunction traceFolds) (hu : U.IsMinimal) :
    ∃ i : sectors.Index, ∃ e : sector.{w} sectors i ≅ ofProjector.{w} U, e.inv = dagger e.hom := by
  obtain ⟨i,e,h⟩ := sectors.covers U hu
  refine ⟨i, imageEmbedding.{w}.mapIso e, ?_⟩
  change imageEmbedding.{w}.map e.inv = dagger (imageEmbedding.{w}.map e.hom)
  rw [h, imageEmbedding_dagger]

include cylinders in
theorem sector_classification (hx : IsSector X) :
    ∃! i : sectors.Index, ∃ e : sector.{w} sectors i ≅ X, e.inv = dagger e.hom := by
  obtain ⟨U,hU,v,hv,hv'⟩ := IsSector.exists_unitary_from_minimalProjector cylinders hx
  obtain ⟨i,e,he⟩ := sector_covers_minimal.{w} sectors U hU
  let a : ofProjector.{w} U ≅ X := ⟨v, dagger v, hv, hv'⟩
  let b := e ≪≫ a
  refine ⟨i, ⟨b, ?_⟩, ?_⟩
  · change dagger v ≫ e.inv = dagger (e.hom ≫ v)
    rw [he, dagger_comp]
  · rintro j ⟨g,_⟩
    by_contra hn
    have h := sector_orthogonal sectors hn (g.hom ≫ b.inv)
    apply hx.1
    calc
      𝟙 X = g.inv ≫ (g.hom ≫ b.inv) ≫ b.hom := by simp
      _ = 0 := by rw [h]; simp

include cylinders in
theorem sector_hom_ext {f g : X ⟶ Y}
    (h : ∀ i (u : sector.{w} sectors i ⟶ X), u ≫ f = u ≫ g) : f = g := by
  obtain ⟨d⟩ := atomic cylinders X
  apply d.hom_ext
  intro v
  obtain ⟨i,e,_⟩ := sector_covers_minimal.{w} sectors v.val.obj v.val.minimal
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, ← Category.assoc]
  exact h i (e.hom ≫ v.val.inclusion)

include cylinders in
theorem hartle_hawking_simple (spatial : bordisms.SpatialData) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) :
    IsSector (embedding.{w}.obj (⟨spatial.empty⟩ : CBUvN bordisms partitionFunction traceFolds)) := by
  rw [← ofProjector_identity]
  exact sector_of_minimal cylinders _ (spatial.empty_isMinimal partitionFunction traceFolds)

end Wormholes.TracePairingData.CBU
