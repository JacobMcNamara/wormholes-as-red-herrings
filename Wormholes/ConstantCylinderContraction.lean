module

public import Wormholes.FunctorialQFT
public import Wormholes.SpinContraction
public import Wormholes.EvenPairs
public import Wormholes.BoundaryGluing

/-!
# A fixed bordism f representing C_A(t) for every t > 0

By non-degeneracy (4.8), f̂ = id. We compute the result of adjoining
|f⟩ to a state on A. A single contraction identity then gives an
inner product on ℋ̃_A. This argument uses the given QFT and does
not require the construction of 𝒯̂.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.FunctorialQFT

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps kets}
  (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

/-- If C_A(t) = f for all t > 0, then f̂ x = x by (4.8). -/
theorem constantCylinder_apply (A : Obj) (f : bordisms.Hom A A)
    (hc : ∀ r : ℝ, 0 < r → cylinders.cyl A r = f) (x : 𝒵.evolution.stateSpace A) : 𝒵.evolution.op f x = x := by
  apply tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ)) tendsto_const_nhds
  apply (𝒵.evolution.nondegenerate A x).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [hc r hr]

/-- The insertion x ↦ |f⟩ ⊗ x, with |f⟩ prepared by |f⟩_Bord. -/
theorem constantCylinder_insertLeft (A : Obj) (f : bordisms.Hom A A)
    (hc : ∀ r : ℝ, 0 < r → cylinders.cyl A r = f) (x : 𝒵.evolution.stateSpace A) :
    𝒵.evolution.op (boundaryOps.insertLeft A f f f) x =
      𝒵.pure (disjointUnion.obj A (kets.bar A)) A (𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one)
        x := by
  rw [BoundaryOps.insertLeft, 𝒵.evolution.comp, ContinuousLinearMap.comp_apply, 𝒵.post,
    𝒵.constantCylinder_apply A f hc, 𝒵.unitL]
  change 𝒵.evolution.op (disjointUnion.pair (kets.ketBordism A A f) f)
    (𝒵.gradedFactorization.pure spatial.empty A 𝒵.evolution.one x) = _
  rw [𝒵.gradedFactorization.naturality, 𝒵.constantCylinder_apply A f hc]
  rfl

/-- Take |f⟩ ⊗ x and |f⟩ ⊗ y. In the second state exchange the
outer copies of A and apply θ_{Ā} to the middle factor. The resulting
inner product equals ⟨x, y⟩ by the assumed contraction identity. -/
theorem constantCylinder_contraction_inner (A : Obj) (f : bordisms.Hom A A)
    (hc : ∀ r : ℝ, 0 < r → cylinders.cyl A r = f)
    (hcontraction : bordisms.comp (bordisms.dag (boundaryOps.insertLeft A f f f))
      (boundaryOps.post (boundaryOps.exchangeOuterLeft A (kets.bar A)) (boundaryOps.insertLeft A f f f)) = f)
    (x y : 𝒵.evolution.stateSpace A) :
    inner ℂ (𝒵.pure (disjointUnion.obj A (kets.bar A)) A (𝒵.evolution.op (kets.ketBordism A A f)
      𝒵.evolution.one) x)
      (𝒵.map (boundaryOps.exchangeOuterLeft A (kets.bar A))
        (𝒵.pure (disjointUnion.obj A (kets.bar A)) A (𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one)
          y)) =
      inner ℂ x y := by
  rw [← 𝒵.constantCylinder_insertLeft A f hc x, ← 𝒵.constantCylinder_insertLeft A f hc y, ← 𝒵.post,
    ← ContinuousLinearMap.adjoint_inner_right, ← 𝒵.evolution.adjoint,
    ← ContinuousLinearMap.comp_apply, ← 𝒵.evolution.comp, hcontraction, 𝒵.constantCylinder_apply A f hc]

/-- If ζ(tr_Bord f) = 1 then ‖ |f⟩ ‖ = 1, by (3.22) and (3.32). -/
theorem constantCylinder_ket_norm (A : Obj) (f : bordisms.Hom A A)
    (hc : ∀ r : ℝ, 0 < r → cylinders.cyl A r = f)
    (htrace : partitionFunction.ζ (bordisms.bordismTrace f) = 1) :
    ‖𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one‖ = 1 := by
  have hf : bordisms.dag f = f := by
    have h := cylinders.self A 1 one_pos
    rwa [hc 1 one_pos] at h
  have hi : bordisms.comp f f = f := by
    have h := cylinders.add A 1 1 one_pos one_pos
    rw [hc 1 one_pos, hc (1 + 1) (add_pos one_pos one_pos)] at h
    exact h.symm
  have hinner := kets.inner_ketBordism 𝒵.evolution f f
  rw [TracePairingData.tracePairing, hf, hi, htrace] at hinner
  have hsq := norm_sq_eq_re_inner (𝕜 := ℂ) (𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one)
  rw [hinner] at hsq
  change ‖𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one‖ ^ 2 = 1 at hsq
  nlinarith [norm_nonneg (𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one)]

/-- Every nonzero even tensor has a nonzero coefficient against a pure
tensor whose two factors have the same parity. -/
theorem exists_sameParity_coefficient {A B : Obj} (z : 𝒵.evolution.stateSpace (disjointUnion.obj A B))
    (hz : z ≠ 0) (heven : (𝒵.grade (disjointUnion.obj A B)).parity z = z) :
    ∃ (p : Bool) (a : 𝒵.evolution.stateSpace A) (b : 𝒵.evolution.stateSpace B),
      (𝒵.grade A).Homogeneous p a ∧ (𝒵.grade B).Homogeneous p b ∧
        inner ℂ (𝒵.pure A B a b) z ≠ 0 := by
  by_contra! h
  have hzinner : inner ℂ z z = 0 := by
    have he := 𝒵.gradedFactorization.ext_on_even_pure
      (L := innerSL ℂ z) (M := 0) (fun p a b ha hb => ?_) z heven
    · exact he
    · change inner ℂ z (𝒵.pure A B a b) = 0
      exact inner_eq_zero_symm.mp (h p a b ha hb)
  exact hz (inner_self_eq_zero.mp hzinner)

end Wormholes.TracePairingData.FunctorialQFT
