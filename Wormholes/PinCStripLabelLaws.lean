module

public import Wormholes.PinCStripFunctor
public import Wormholes.PinCStripNatural

/-!
# Orientation and normal under composition of strip maps

On the central slice, the transition for a composite is the product
of the two changes of frame. Multiplicativity of the determinant and
the linear action on the normal propagate both conditions through
composition. For the identity they are the original overlap laws.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

variable {V M VectorSpace ChartIndex M' E' J' M'' E'' J'' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace M'']
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {b b' b'' : ℝ} {cover : ChartIndex → Set M} {U' : J' → Set M'} {U'' : J'' → Set M''}
  {coframes : TimeDependentCoframes V VectorSpace cover b} {coframes' : TimeDependentCoframes V E' U' b'}
    {c'' : TimeDependentCoframes V E'' U'' b''}
  {h : b ≤ b'} {h' : b' ≤ b''} {f : M → M'} {f' : M' → M''}
  (d : StripMap coframes coframes' h f) (e : StripMap coframes' c'' h' f')
  (base' : M' → J') (hb' : ∀ x, x ∈ U' (base' x))

theorem comp_atZero_change (i : ChartIndex) (j : J'') (x : M) :
    (d.comp e base' hb').atZero.change i j x =
      e.atZero.change (base' (f x)) j (f x) * d.atZero.change i (base' (f x)) x := rfl

variable {A H A' H' A'' H'' : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [TopologicalSpace H']
  [NormedAddCommGroup A''] [NormedSpace ℝ A''] [TopologicalSpace H'']
  {smoothModel : ModelWithCorners ℝ A H} {smoothModel' : ModelWithCorners ℝ A' H'}
  {I'' : ModelWithCorners ℝ A'' H''}
  [ChartedSpace H M] [ChartedSpace H' M'] [ChartedSpace H'' M'']
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine)
  (unitDet' : UnitDetSection smoothModel' (coframes'.fixed.slice.map (frame V)) DetLine)
  (o'' : UnitDetSection I'' (c''.fixed.slice.map (frame V)) DetLine)
  (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V)))
  (unitNormal' : UnitNormal smoothModel' (coframes'.fixed.slice.map (frame V)))
  (n'' : UnitNormal I'' (c''.fixed.slice.map (frame V)))

theorem comp_preservesOrientation (ho : d.PreservesOrientation unitDet unitDet')
    (ho' : e.PreservesOrientation unitDet' o'') :
    (d.comp e base' hb').PreservesOrientation unitDet o'' := by
  intro i j x hx hz
  let k := base' (f x)
  rw [comp_atZero_change, map_mul]
  change LinearMap.det ((frame V (e.atZero.change k j (f x))).toLinearMap.comp
    (frame V (d.atZero.change i k x)).toLinearMap) • unitDet.coord i x = _
  rw [LinearMap.det_comp, mul_smul, ho i k x hx (hb' _)]
  exact ho' k j (f x) (hb' _) hz

theorem comp_preservesNormal (hn : d.PreservesNormal unitNormal unitNormal')
    (hn' : e.PreservesNormal unitNormal' n'') :
    (d.comp e base' hb').PreservesNormal unitNormal n'' := by
  intro i j x hx hz
  rw [comp_atZero_change, map_mul, comp_frame, hn i _ x hx (hb' _)]
  exact hn' _ j (f x) (hb' _) hz

variable (coframes)

theorem identity_atZero_change (i j : ChartIndex) (x : M) (hx : x ∈ cover i ∩ cover j) :
    (identity coframes).atZero.change i j x = coframes.fixed.slice.transition i j x :=
  (coframes.fixed_slice i j x hx).symm

theorem identity_preservesOrientation : (identity coframes).PreservesOrientation unitDet unitDet := by
  intro i j x hi hj
  rw [identity_atZero_change coframes i j x ⟨hi,hj⟩, ← Cocycle.transition_map]
  exact unitDet.change i j x ⟨hi,hj⟩

theorem identity_preservesNormal : (identity coframes).PreservesNormal unitNormal unitNormal := by
  intro i j x hi hj
  rw [identity_atZero_change coframes i j x ⟨hi,hj⟩, ← Cocycle.transition_map]
  exact unitNormal.change i j x ⟨hi,hj⟩

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap
