module

public import Wormholes.HartleHawkingSector
public import Wormholes.FiniteSectorDisplacement

/-!
# Theorem 1.1(c) and the simple objects μ ≠ ∅

In ℋ̃_A, the image of a minimal projector representing the tensor
unit is contained in the closed span of manifold states. The image of
a minimal projector representing any other μ is orthogonal to this
span, since Hom(∅ → μ) = 0. Thus it suffices to show that for μ ≠ ∅
there is no nonzero G-invariant vector in 𝒵(μ).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.Realization

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)

open EuclideanEvolution

/-- The image of a morphism from ∅ lies in the closed span of manifold states. -/
theorem from_empty_mem_preparedSubspace (Y : ProjectorImage bordisms partitionFunction identities.traceFolds)
    (f : identityProjector partitionFunction identities.traceFolds spatial.empty ⟶ Y)
      (x : 𝒵.evolution.stateSpace spatial.empty) :
    supportedLift 𝒵.presentation f x ∈ preparedSubspace (𝒵.evolution.prepare Y.obj) := by
  let leftFamily : bordisms.LeftFamily partitionFunction spatial.empty Y.obj := f.val
  have hT : InBicommutant partitionFunction identities.traceFolds leftFamily := f.property.1
  change lift 𝒵.presentation hT x ∈ preparedSubspace (𝒵.evolution.prepare Y.obj)
  have hω : lift 𝒵.presentation hT 𝒵.evolution.one ∈
      preparedSubspace (𝒵.evolution.prepare Y.obj) := by
    change lift 𝒵.presentation hT 𝒵.evolution.one ∈
      (preparedSubspace (𝒵.evolution.prepare Y.obj) : Set (𝒵.evolution.stateSpace Y.obj))
    rw [← range_lift_one_eq_preparedSubspace 𝒵.presentation (traceFolds := identities.traceFolds)]
    exact ⟨⟨leftFamily, hT⟩, rfl⟩
  rw [← 𝒵.evolution.empty_eq_smul_one x, map_smul]
  exact Submodule.smul_mem _ _ hω

/-- If the image of the projector is isomorphic to ∅, every vector
fixed by the projector lies in the closed span of manifold states. -/
theorem mem_preparedSubspace_of_unit_iso (Y : ProjectorImage bordisms partitionFunction identities.traceFolds)
    (e : identityProjector partitionFunction identities.traceFolds spatial.empty ≅ Y)
    (x : 𝒵.evolution.stateSpace Y.obj) (hx : liftProjector 𝒵.presentation Y x = x) :
    x ∈ preparedSubspace (𝒵.evolution.prepare Y.obj) := by
  have h := 𝒵.from_empty_mem_preparedSubspace Y e.hom
    (supportedLift 𝒵.presentation e.inv x)
  have he : supportedLift 𝒵.presentation e.hom (supportedLift 𝒵.presentation e.inv x) = x := by
    rw [← ContinuousLinearMap.comp_apply, ← supportedLift_comp, e.inv_hom_id]
    exact hx
  exact he ▸ h

variable (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)

/-- Apply this to the chosen representative of ∅. -/
theorem unit_sector_mem_preparedSubspace (x : 𝒵.sectorFiber sectors (sectors.unitIndex spatial)) :
    (x : 𝒵.evolution.stateSpace (sectors.rep (sectors.unitIndex spatial)).obj) ∈
      preparedSubspace (𝒵.evolution.prepare (sectors.rep (sectors.unitIndex spatial)).obj) :=
  𝒵.mem_preparedSubspace_of_unit_iso _ (sectors.unitIso spatial).symm x (projSpace_fixed _ x)

/-- For μ ≠ ∅, the projector onto μ annihilates the closed span of manifold states. -/
theorem nonunit_projector_preparedSubspace_zero (i : sectors.Index) (hi : i ≠ sectors.unitIndex spatial)
    (y : 𝒵.evolution.stateSpace (sectors.rep i).obj)
    (hy : y ∈ preparedSubspace (𝒵.evolution.prepare (sectors.rep i).obj)) :
    liftProjector 𝒵.presentation (sectors.rep i) y = 0 := by
  change y ∈ (preparedSubspace (𝒵.evolution.prepare (sectors.rep i).obj) : Set _) at hy
  rw [← range_lift_one_eq_preparedSubspace 𝒵.presentation (traceFolds := identities.traceFolds)] at hy
  obtain ⟨⟨T, hT⟩, rfl⟩ := hy
  let f : identityProjector partitionFunction identities.traceFolds spatial.empty ⟶ sectors.rep i :=
    ⟨fun B => ((sectors.rep i).projector B).comp (T B),
      inBicommutant_comp partitionFunction identities.traceFolds hT (sectors.rep i).isProjector.mem,
      fun B x => (sectors.rep i).isProjector.idem B (T B x), fun _ _ => rfl⟩
  have hg := sectors.separate (sectors.unitIndex spatial) i (Ne.symm hi) ((sectors.unitIso spatial).hom ≫ f)
  have hf : f = 0 := (cancel_epi (sectors.unitIso spatial).hom).mp (by
    simpa using hg)
  have hz : supportedLift 𝒵.presentation f = 0 := by
    rw [hf]
    exact map_zero (liftLinear 𝒵.presentation identities.traceFolds spatial.empty (sectors.rep i).obj)
  change lift 𝒵.presentation
    (inBicommutant_comp partitionFunction identities.traceFolds hT (sectors.rep i).isProjector.mem) = 0 at hz
  rw [lift_comp 𝒵.presentation hT (sectors.rep i).isProjector.mem] at hz
  exact DFunLike.congr_fun hz 𝒵.evolution.one

/-- For μ ≠ ∅, the image of the projector is orthogonal to the closed span of manifold states. -/
theorem nonunit_sector_orthogonal_preparedSubspace (i : sectors.Index) (hi : i ≠ sectors.unitIndex spatial)
    (x : 𝒵.sectorFiber sectors i) (y : 𝒵.evolution.stateSpace (sectors.rep i).obj)
    (hy : y ∈ preparedSubspace (𝒵.evolution.prepare (sectors.rep i).obj)) :
    inner ℂ y (x : 𝒵.evolution.stateSpace (sectors.rep i).obj) = 0 := by
  calc
    _ = inner ℂ y (liftProjector 𝒵.presentation (sectors.rep i) x) := by
      rw [projSpace_fixed]
    _ = inner ℂ ((liftProjector 𝒵.presentation (sectors.rep i)).adjoint y) x :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = 0 := by
      rw [liftProjector_adjoint, 𝒵.nonunit_projector_preparedSubspace_zero sectors i hi y hy,
        inner_zero_left]

/-- For μ ≠ ∅, only 0 in the image belongs to this closed span. -/
theorem nonunit_sector_notMem_preparedSubspace (i : sectors.Index) (hi : i ≠ sectors.unitIndex spatial)
    (x : 𝒵.sectorFiber sectors i) (hx : x ≠ 0) :
    (x : 𝒵.evolution.stateSpace (sectors.rep i).obj) ∉ preparedSubspace (𝒵.evolution.prepare (sectors.rep
      i).obj) := by
  intro h
  have hz := 𝒵.nonunit_sector_orthogonal_preparedSubspace sectors i hi x x h
  exact hx (Subtype.ext (inner_self_eq_zero.mp hz))

/-- Part (c) is equivalent to 𝒵(μ)^G = 0 for each μ ≠ ∅. -/
theorem invariantStates_iff_sectors :
    𝒵.InvariantStates ↔ ∀ i : sectors.Index, i ≠ sectors.unitIndex spatial →
      ∀ x : 𝒵.sectorFiber sectors i, x ≠ 0 →
        ∃ g : 𝒵.Aut, 𝒵.action (sectors.rep i).obj g x.val ≠ x.val := by
  constructor
  · rintro ⟨_, _, _, hfixed⟩ i hi x hx
    have hn := 𝒵.nonunit_sector_notMem_preparedSubspace sectors i hi x hx
    rw [hfixed, mem_fixedSubspace_iff] at hn
    exact not_forall.mp hn
  · intro hmove
    apply 𝒵.invariantStates_iff_finiteDisplacement.mpr
    intro A x hminimal hn
    obtain ⟨p, hp, hpx⟩ := hminimal
    let Y : ProjectorImage bordisms partitionFunction identities.traceFolds := ⟨A, p, hp.1⟩
    obtain ⟨i, e, he⟩ := sectors.covers Y hp
    have hi : i ≠ sectors.unitIndex spatial := by
      intro h
      subst i
      exact hn (𝒵.mem_preparedSubspace_of_unit_iso Y ((sectors.unitIso spatial).symm ≪≫ e) x hpx)
    let u := imageActionUnitary 𝒵.presentation e he
    let z : imageHilbert 𝒵.presentation Y := ⟨x, (mem_projSpace _ _).mpr hpx⟩
    let y : 𝒵.sectorFiber sectors i := u.symm z
    have hy : y ≠ 0 := by
      intro h
      have hz : z = 0 := by
        have hu := congrArg u h
        simpa only [y, LinearIsometryEquiv.apply_symm_apply, map_zero] using hu
      have hx : x = 0 := congrArg Subtype.val hz
      exact hn (hx ▸ Submodule.zero_mem _)
    obtain ⟨g, hg⟩ := hmove i hi y hy
    apply (𝒵.moved_iff A x).mp
    refine ⟨g, fun hgx => hg ?_⟩
    have hyv : (y : 𝒵.evolution.stateSpace (sectors.rep i).obj) = supportedLift 𝒵.presentation e.inv x := by
      exact (congrArg Subtype.val (imageActionUnitary_symm_apply 𝒵.presentation e he z)).trans
        (imageAction_apply 𝒵.presentation e.inv z)
    rw [hyv]
    have hc := 𝒵.evolution.symmetry_intertwines_lift 𝒵.gradedTensor.constraints identities.traceFolds
      𝒵.presentation
      (show InBicommutant partitionFunction identities.traceFolds e.inv.val from e.inv.property.1) g
    exact (DFunLike.congr_fun hc x).trans (congrArg (supportedLift 𝒵.presentation e.inv) hgx)

end Wormholes.TracePairingData.Realization
