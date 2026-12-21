module

public import Wormholes.SourceTimeChartChange

/-!
# Recovering a smooth change of time charts from its zero slice

The only spatial datum is the map induced at time zero. A bijection
there, together with local intertwining of translations, gives a
global isomorphism over the prescribed change of time.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime.ProductTimeCoordinate

open CategoryTheory Set

universe u v h b b'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {M N U : Spacetime.{u} smoothModel} {SpatialFactor : Type b} {Q : Type b'}
  [TopologicalSpace SpatialFactor] [TopologicalSpace Q]
  (timeCoordinate₁ : ProductTimeCoordinate M SpatialFactor) (timeCoordinate₂ : ProductTimeCoordinate N Q)
  (i : U ⟶ M) (j : U ⟶ N) (σ : ℝ →+ ℝ)

def EquivariantOn : Prop := ∀ t x y, timeCoordinate₁.timeTranslation t (i x) = i y →
    timeCoordinate₂.timeTranslation (σ t) (j x) = j y

variable (h : timeCoordinate₁.coordinates ⁻¹' Cylinder.zero SpatialFactor ⊆ range i.toFun)

include h in
theorem zero_point (p : SpatialFactor) : ∃ y, timeCoordinate₁.coordinates (i y) = (0,p) := by
  obtain ⟨y, hy⟩ := h (show timeCoordinate₁.coordinates.symm (0,p) ∈ timeCoordinate₁.coordinates ⁻¹'
    Cylinder.zero SpatialFactor by
    rw [Set.mem_preimage,timeCoordinate₁.coordinates.apply_symm_apply]; rfl)
  exact ⟨y, (congrArg timeCoordinate₁.coordinates hy).trans (timeCoordinate₁.coordinates.apply_symm_apply _)⟩

variable (hj : BijOn j.toFun ((timeCoordinate₁.coordinates ∘ i.toFun) ⁻¹' Cylinder.zero SpatialFactor)
    (timeCoordinate₂.coordinates ⁻¹' Cylinder.zero Q))
  (he : timeCoordinate₁.EquivariantOn timeCoordinate₂ i j σ)

include h hj he in
theorem spatial :
    ∃ f : SpatialFactor → Q, Function.Bijective f ∧
      ∀ x, timeCoordinate₂.coordinates (j x) = (σ (timeCoordinate₁.coordinates (i x)).1,
        f (timeCoordinate₁.coordinates (i x)).2) := by
  choose a ha using timeCoordinate₁.zero_point i h
  let f (p : SpatialFactor) := (timeCoordinate₂.coordinates (j (a p))).2
  have h0 (p : SpatialFactor) : a p ∈ (timeCoordinate₁.coordinates ∘ i.toFun) ⁻¹' Cylinder.zero SpatialFactor :=
    congrArg Prod.fst (ha p)
  have h1 (p : SpatialFactor) : timeCoordinate₂.coordinates (j (a p)) = (0,f p) := Prod.ext (hj.mapsTo
    (h0 p)) rfl
  have hc (x : U.space) : timeCoordinate₂.coordinates (j x) = (σ (timeCoordinate₁.coordinates (i x)).1,
    f (timeCoordinate₁.coordinates (i x)).2) := by
    have ht : timeCoordinate₁.timeTranslation (timeCoordinate₁.coordinates (i x)).1 (i (a
      (timeCoordinate₁.coordinates (i x)).2)) = i x := by
      apply timeCoordinate₁.coordinates.injective
      rw [timeCoordinate₁.coord,ha]
      simp
    rw [← he _ _ _ ht, timeCoordinate₂.coord, h1]
    simp
  refine ⟨f,⟨?_,?_⟩,hc⟩
  · intro p q hp
    have e := hj.injOn (h0 p) (h0 q) (timeCoordinate₂.coordinates.injective (by rw [h1,h1,hp]))
    exact congrArg Prod.snd ((ha p).symm.trans ((congrArg (timeCoordinate₁.coordinates ∘ i.toFun) e).trans
      (ha q)))
  · intro q
    obtain ⟨x,_,hx⟩ := hj.surjOn (show timeCoordinate₂.coordinates.symm (0,q) ∈ timeCoordinate₂.coordinates
      ⁻¹' Cylinder.zero Q by
      rw [Set.mem_preimage,timeCoordinate₂.coordinates.apply_symm_apply]; rfl)
    exact ⟨_,congrArg Prod.snd ((hc x).symm.trans
      ((congrArg timeCoordinate₂.coordinates hx).trans (timeCoordinate₂.coordinates.apply_symm_apply _)))⟩

include h hj he in
theorem exists_iso (hs : Function.Bijective σ) :
    ∃ m : M ≅ N, i ≫ m.hom = j ∧ (∀ x, (timeCoordinate₂.coordinates (m.hom x)).1 =
      σ (timeCoordinate₁.coordinates x).1) ∧
      ∀ t, timeCoordinate₁.timeTranslation t ≫ m.hom = m.hom ≫ timeCoordinate₂.timeTranslation (σ t) := by
  obtain ⟨f,hf,hc⟩ := timeCoordinate₁.spatial timeCoordinate₂ i j σ h hj he
  exact ⟨timeCoordinate₁.changeIso timeCoordinate₂ i j σ f h hc hs hf, timeCoordinate₁.change_comp
    timeCoordinate₂ i j σ f h hc,
    fun x => congrArg Prod.fst (timeCoordinate₁.change_coord timeCoordinate₂ i j σ f h hc x),
      timeCoordinate₁.change_timeTranslation timeCoordinate₂ i j σ f h hc⟩

end Wormholes.Spatial.Germ.Spacetime.ProductTimeCoordinate
