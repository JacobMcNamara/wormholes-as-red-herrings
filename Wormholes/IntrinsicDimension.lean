module

public import Wormholes.SectorUnitary

/-!
# Intrinsic dimension of a minimal projection

A minimal projection is represented by a unique Hilbert–Schmidt
morphism. Its squared Hilbert–Schmidt norm can be computed using any
isometry from the image of the projection. Applying this to a unitary
and its adjoint shows that dimension is invariant under unitary
isomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.ProjectorImage

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (cylinders : bordisms.CylinderSemigroup)

/-- The squared Hilbert norm of the arrow representing a minimal projection. -/
def dimension (p : ProjectorImage bordisms partitionFunction traceFolds) (hp : p.IsMinimal) : ℝ :=
  ‖Classical.choose (minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hp)‖ ^ 2

theorem dimension_eq (p : ProjectorImage bordisms partitionFunction traceFolds) (hp : p.IsMinimal)
    (a : bordisms.HSHom partitionFunction p.obj p.obj) (ha : regularL partitionFunction traceFolds a =
      p.projector) :
    p.dimension cylinders hp = ‖a‖ ^ 2 := by
  have he := regularL_injective partitionFunction traceFolds cylinders
    ((Classical.choose_spec (minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hp)).trans ha.symm)
  rw [dimension, he]

theorem dimension_ge_one (p : ProjectorImage bordisms partitionFunction traceFolds) (hp : p.IsMinimal) :
    1 ≤ p.dimension cylinders hp := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hp
  rw [p.dimension_eq cylinders hp a ha]
  exact one_le_pow₀ (projector_norm_one_le partitionFunction traceFolds hp.1 hp.2.1 ha)

variable {p q : ProjectorImage bordisms partitionFunction traceFolds}

/-- Every supported arrow with a regularly represented source projection
has a Hilbert representative obtained by applying it to the source. -/
theorem regularL_apply_source (f : p ⟶ q) (a : bordisms.HSHom partitionFunction p.obj p.obj)
    (ha : regularL partitionFunction traceFolds a = p.projector) :
    regularL partitionFunction traceFolds (f.val p.obj a) = f.val := by
  rw [multiplier_regularL_family partitionFunction traceFolds f.property.1, ha]
  funext A
  exact ContinuousLinearMap.ext (f.property.2.2 A)

/-- The squared norm of an isometry's Hilbert representative measures
the dimension of its source. -/
theorem dimension_eq_of_isometry (hp : p.IsMinimal) (f : p ⟶ q)
    (hf : f ≫ imageDagger partitionFunction traceFolds f = 𝟙 p)
    (u : bordisms.HSHom partitionFunction p.obj q.obj) (hu : regularL partitionFunction traceFolds u = f.val) :
    p.dimension cylinders hp = ‖u‖ ^ 2 := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hp
  have hau : f.val p.obj a = u :=
    regularL_injective partitionFunction traceFolds cylinders ((regularL_apply_source f a ha).trans hu.symm)
  have hfix : p.projector p.obj a = a :=
    regularL_injective partitionFunction traceFolds cylinders
      ((projector_subvector partitionFunction traceFolds hp.1 hp.1.under_self hp.1 ha).trans ha.symm)
  have hid : (f.val p.obj).adjoint (f.val p.obj a) = p.projector p.obj a :=
    congrArg (fun g : p ⟶ p => g.val p.obj a) hf
  rw [p.dimension_eq cylinders hp a ha, ← hau, norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right, hid, hfix]

/-- The same dimension is obtained at either endpoint of a unitary. -/
theorem dimension_iso (hp : p.IsMinimal) (hq : q.IsMinimal) (e : p ≅ q)
    (he : e.inv = imageDagger partitionFunction traceFolds e.hom) :
    p.dimension cylinders hp = q.dimension cylinders hq := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hp
  let u := e.hom.val p.obj a
  have hu : regularL partitionFunction traceFolds u = e.hom.val := regularL_apply_source e.hom a ha
  have hd : regularL partitionFunction traceFolds (bordisms.dagger partitionFunction u) = e.inv.val := by
    rw [he]
    funext A
    rw [imageDagger_apply, ← hu]
    exact (compose_adjoint partitionFunction traceFolds A u).symm
  have hi : e.hom ≫ imageDagger partitionFunction traceFolds e.hom = 𝟙 p := by rw [← he, e.hom_inv_id]
  have hj : e.inv ≫ imageDagger partitionFunction traceFolds e.inv = 𝟙 q := by
    rw [he, imageDagger_invol, ← he, e.inv_hom_id]
  rw [dimension_eq_of_isometry cylinders hp e.hom hi u hu,
    dimension_eq_of_isometry cylinders hq e.inv hj _ hd, LinearIsometryEquiv.norm_map]

/-- A nonzero intertwiner between two minimal projections already
forces equality of dimensions. -/
theorem dimension_eq_of_nonzero (hp : p.IsMinimal) (hq : q.IsMinimal)
    {f : p ⟶ q} (hf : f ≠ 0) : p.dimension cylinders hp = q.dimension cylinders hq := by
  obtain ⟨e, he⟩ := unitary_iso_of_nonzero cylinders hp hq hf
  exact dimension_iso cylinders hp hq e he

end Wormholes.TracePairingData.ProjectorImage
