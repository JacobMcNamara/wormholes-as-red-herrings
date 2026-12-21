module

public import Wormholes.GermGaugeReflection
public import Wormholes.GermLiftComposite

/-!
# The reflection fixing the slice pointwise on an independent covering

Restrict the globally constructed lift to the germ. The uniqueness
test and naturality work for changes that exist only on a neighborhood
of the slice. An action of a discrete structure group over the identity
commutes with the global lift.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Filter
open scoped Topology

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
  {p : E → ℝ × X} (hp : IsCoveringMap p)

local notation "S" => p ⁻¹' (zero X)
local notation "reflectionArrow" => Arrow.mk (reflection X)

def gaugeProjection : Projection (S) (zero X) :=
  ⟨p, fun _ h => h, fun _ _ => hp.continuous.continuousAt⟩

def gaugeMap : Map (S) (S) where
  partialHomeomorph := (gaugeReflection hp).toOpenPartialHomeomorph
  source := Set.subset_univ _
  target := Set.subset_univ _
  maps x hx := by
    change gaugeReflection hp x ∈ (S)
    rw [gaugeReflection_fixed hp x hx]
    exact hx
  back x hx := by
    change gaugeReflection hp x ∈ (S)
    rw [gaugeReflection_fixed hp x hx]
    exact hx

def gaugeGerm : Arrow (S) (S) := Arrow.mk (gaugeMap hp)

theorem gaugeGerm_lifts :
    (gaugeGerm hp).Lifts (gaugeProjection hp) (gaugeProjection hp) (reflectionArrow) :=
  (Arrow.mk_lifts_iff (gaugeMap hp) (reflection X)).mpr
    fun _ _ => Eventually.of_forall (gaugeReflection_proj hp)

theorem gaugeGerm_fixed : (gaugeGerm hp).FixesSlice :=
  (Arrow.fixesSlice_mk_iff (gaugeMap hp)).mpr fun x hx => gaugeReflection_fixed hp x hx

theorem gaugeGerm_square : (gaugeGerm hp).trans (gaugeGerm hp) = Arrow.refl (S) :=
  Arrow.mk_eq.mpr fun _ _ => Eventually.of_forall (gaugeReflection_square hp)

theorem gaugeGerm_unique {f : Arrow (S) (S)}
    (hf : f.Lifts (gaugeProjection hp) (gaugeProjection hp) (reflectionArrow))
    (hw : f.FixesSlice) : f = gaugeGerm hp :=
  (hf.eq_iff_onSlice (gaugeGerm_lifts hp) hp.isLocalHomeomorph.isLocallyInjective).mpr
    (Eq.trans hw (Eq.symm (gaugeGerm_fixed hp)))

variable {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F]
  {q : F → ℝ × Y} (hq : IsCoveringMap q)

theorem gaugeGerm_natural {k : Arrow (zero X) (zero Y)}
    {f : Arrow (S) (q ⁻¹' (zero Y))}
    (hf : f.Lifts (gaugeProjection hp) (gaugeProjection hq) k)
    (hk : (reflectionArrow).trans k = k.trans (Arrow.mk (reflection Y))) :
    (gaugeGerm hp).trans f = f.trans (gaugeGerm hq) := by
  have hl := (gaugeGerm_lifts hp).trans hf
  rw [hk] at hl
  apply (hl.eq_iff_onSlice (hf.trans (gaugeGerm_lifts hq))
    hq.isLocalHomeomorph.isLocallyInjective).mpr
  have hx : (gaugeGerm hp).onSlice = Homeomorph.refl _ := gaugeGerm_fixed hp
  have hy : (gaugeGerm hq).onSlice = Homeomorph.refl _ := gaugeGerm_fixed hq
  rw [Arrow.onSlice_trans, Arrow.onSlice_trans, hx, hy]
  exact Homeomorph.ext fun _ => rfl

theorem gaugeReflection_equivariant (a : E → E) (ha : Continuous a) (he : ∀ x, p (a x) = p x)
    (x : E) : gaugeReflection hp (a x) = a (gaugeReflection hp x) := by
  have h : gaugeReflection hp ∘ a = a ∘ gaugeReflection hp := by
    apply gaugeLift_ext hp hp ((gaugeReflection hp).continuous.comp ha)
      (ha.comp (gaugeReflection hp).continuous)
    · intro y
      rw [Function.comp_apply, Function.comp_apply, gaugeReflection_proj hp, he, he,
        gaugeReflection_proj hp]
    · intro y hy
      rw [Function.comp_apply, Function.comp_apply, gaugeReflection_fixed hp y hy,
        gaugeReflection_fixed hp (a y) (by rw [he]; exact hy)]
  exact congrFun h x

end Wormholes.Spatial.Germ.Cylinder
