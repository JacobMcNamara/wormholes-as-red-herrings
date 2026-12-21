module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Order.Zorn
public import Mathlib.Logic.Small.Basic

/-!
# Orthogonal extraction from a total family of intertwiners

Suppose the images of all bounded intertwiners from a family of
unitary representations span densely in another representation. One
can select intertwiners with mutually orthogonal ranges still spanning
densely. The selected family can be indexed in the universe of the
target Hilbert space, even if the source family is larger.
-/

@[expose] public noncomputable section

namespace SuperHilbert

universe h

variable {G I : Type*} [Group G]
  {V : I → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  {W : Type h} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : ∀ i, G →* (V i ≃ₗᵢ[ℂ] V i)) (σ : G →* (W ≃ₗᵢ[ℂ] W))

/-- The orthogonal projection onto an invariant closed space intertwines. -/
theorem starProjection_intertwines (K : Submodule ℂ W) [K.HasOrthogonalProjection]
    (hk : ∀ g x, x ∈ K → σ g x ∈ K) (g : G) (x : W) :
    K.starProjection (σ g x) = σ g (K.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (hk g _ (K.orthogonalProjectionOnto x).property) ?_
  rw [← map_sub, Submodule.mem_orthogonal]
  intro y hy
  have h := (K.mem_orthogonal _).mp (K.sub_starProjection_mem_orthogonal x)
    _ (hk g⁻¹ y hy)
  rw [map_inv] at h
  change inner ℂ ((σ g).symm y) _ = 0 at h
  rw [← (σ g).inner_map_map ((σ g).symm y), LinearIsometryEquiv.apply_symm_apply] at h
  exact h

private structure Image where
  index : I
  op : V index →L[ℂ] W
  nz : op ≠ 0
  intertwines : ∀ g x, op (ρ index g x) = σ g (op x)

namespace Image

variable {ρ σ}

private def perp (u v : Image ρ σ) : Prop :=
  ∀ x y, inner ℂ (u.op x) (v.op y) = 0

private theorem maximal (ρ : ∀ i, G →* (V i ≃ₗᵢ[ℂ] V i)) (σ : G →* (W ≃ₗᵢ[ℂ] W)) :
    ∃ s : Set (Image ρ σ), s.Pairwise perp ∧
      ∀ u : Image ρ σ, (∀ v ∈ s, perp v u) → False := by
  let families : Set (Set (Image ρ σ)) := {s | s.Pairwise perp}
  have bound : ∀ c ⊆ families, IsChain (· ⊆ ·) c → ∃ u ∈ families, ∀ s ∈ c, s ⊆ u := by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    exact (Set.pairwise_sUnion hchain.directedOn).mpr fun _ hs => hc hs
  obtain ⟨s, hs, hmax⟩ := zorn_subset families bound
  refine ⟨s, hs, ?_⟩
  intro u hu
  have hs' : s.Pairwise perp := hs
  have hin : insert u s ∈ families :=
    hs'.insert fun v hv _ => ⟨fun x y => inner_eq_zero_symm.mp (hu v hv y x), hu v hv⟩
  have hsub : insert u s ⊆ s := hmax hin (Set.subset_insert u s)
  apply u.nz
  exact ContinuousLinearMap.ext fun x =>
    inner_self_eq_zero.mp (hu u (hsub (Set.mem_insert u s)) x x)

private theorem small {s : Set (Image ρ σ)} (hs : s.Pairwise perp) : Small.{h} s := by
  have hex (u : s) : ∃ x, u.val.op x ≠ 0 := by
    by_contra! h
    exact u.val.nz (ContinuousLinearMap.ext h)
  choose x hx using hex
  apply small_of_injective (f := fun u : s => u.val.op (x u))
  intro u v e
  by_contra h
  have ho := hs u.property v.property (Subtype.val_injective.ne h) (x u) (x v)
  dsimp only at e
  rw [← e] at ho
  exact hx u (inner_self_eq_zero.mp ho)

end Image

/-- Orthogonalize the generating intertwiners, allowing repetitions
of a source representation and a possibly empty index type. -/
theorem orthogonal_intertwiners [CompleteSpace W]
    (dense : Dense (Submodule.span ℂ {x : W | ∃ i, ∃ T : V i →L[ℂ] W,
      (∀ g y, T (ρ i g y) = σ g (T y)) ∧ ∃ y, T y = x} : Set W)) :
    ∃ (J : Type h) (a : J → I) (T : ∀ j, V (a j) →L[ℂ] W),
      (∀ j g y, T j (ρ (a j) g y) = σ g (T j y)) ∧
      (∀ {j k}, j ≠ k → ∀ x y, inner ℂ (T j x) (T k y) = 0) ∧
      (Submodule.span ℂ (Set.range fun p : Σ j, V (a j) => T p.1 p.2)).topologicalClosure = ⊤ := by
  obtain ⟨s, hs, hmax⟩ := Image.maximal ρ σ
  let := Image.small hs
  let e := (equivShrink.{h} s).symm
  let a (j : Shrink.{h} s) := (e j).val.index
  let T (j : Shrink.{h} s) : V (a j) →L[ℂ] W := (e j).val.op
  refine ⟨_, a, T, fun j => (e j).val.intertwines, ?_, ?_⟩
  · intro j k h
    exact hs (e j).property (e k).property (Subtype.val_injective.ne (e.injective.ne h))
  let K := (Submodule.span ℂ (Set.range fun p : Σ j, V (a j) => T p.1 p.2)).topologicalClosure
  have mem (j) (x) : T j x ∈ K :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨j,x⟩, rfl⟩)
  have closed : IsClosed (K : Set W) := Submodule.isClosed_topologicalClosure _
  have hk (g : G) : K ≤ K.comap (σ g).toLinearEquiv.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ (closed.preimage (σ g).continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, x⟩, rfl⟩
    change σ g (T j x) ∈ K
    exact (e j).val.intertwines g x ▸ mem j (ρ (a j) g x)
  let : CompleteSpace K := closed.completeSpace_coe
  have hproj := starProjection_intertwines σ K (fun g _ h => hk g h)
  have hle : (Submodule.span ℂ {x : W | ∃ i, ∃ L : V i →L[ℂ] W,
      (∀ g y, L (ρ i g y) = σ g (L y)) ∧ ∃ y, L y = x}) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, L, hL, x, rfl⟩
    have hzero : L - K.starProjection.comp L = 0 := by
      by_contra hn
      have hact (g) (y) :
          (L - K.starProjection.comp L) (ρ i g y) = σ g ((L - K.starProjection.comp L) y) := by
        simp only [sub_apply, ContinuousLinearMap.comp_apply, hL, hproj, map_sub]
      apply hmax ⟨i, _, hn, hact⟩
      intro v hv z y
      have hz : v.op z ∈ K := by
        obtain ⟨j, hj⟩ := e.surjective ⟨v, hv⟩
        have hj' : (e j).val = v := congrArg Subtype.val hj
        subst v
        exact mem j z
      exact (K.mem_orthogonal _).mp (K.sub_starProjection_mem_orthogonal (L y)) _ hz
    rw [sub_eq_zero.mp hzero]
    exact (K.orthogonalProjectionOnto (L x)).property
  have h := Submodule.topologicalClosure_minimal _ hle closed
  rw [Submodule.dense_iff_topologicalClosure_eq_top.mp dense] at h
  exact top_unique h

end SuperHilbert
