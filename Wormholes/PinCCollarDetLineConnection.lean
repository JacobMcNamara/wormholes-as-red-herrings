module

public import Wormholes.PinCCylinderRegion
public import Wormholes.PinCCoframeReflection
public import Wormholes.PinCTimeParallel

/-!
# The connection on the complex determinant line on the cylinder and its end charts

The cylinder carries the pullback of the connection on the complex determinant line on
the central slice. Parallel transport to time zero identifies this
connection with the original one on a symmetric strip. A change of
collars therefore takes horizontal curves to horizontal curves in
every translated end chart.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Collar

open Filter CategoryTheory
open scoped Topology

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable (X : Collar.{r,l,u,v,m,j,a} V L b)

/-- The pullback connection uses only the path in the central slice. -/
def cylinderHorizontal (i : X.Index) (p : ℝ → ℝ × X.SliceSpace) (s : ℝ) : Prop :=
  X.tube.horizontal X.base X.hb i (fun r => X.center (p r).2) s

theorem product_horizontal (i : X.Index) (p : ℝ → X.Total) {s : ℝ}
    (hp : (p s).proj.2 ∈ X.cover i) (hc : ContinuousAt (fun r => (p r).proj.2) s)
    (hd : DifferentiableAt ℝ (X.tube.basePath X.base X.hb i p) s) :
    X.cylinderHorizontal i (fun r => ((p r).proj.1.val, (X.product (p r)).2)) s ↔
      X.tube.horizontal X.base X.hb i p s := by
  let q := fun r => X.center (X.product (p r)).2
  let Φ := X.tube.normalize X.base X.hb
  change X.tube.horizontal X.base X.hb i q s ↔ _
  rw [← X.tube.normalize_horizontal X.base X.hb i p hp hc,
    ← X.tube.normalize_horizontal X.base X.hb i q hp hc]
  have hq : DifferentiableAt ℝ (X.tube.fixed.basePath X.base X.hb i (Φ ∘ q)) s :=
    (differentiableAt_const (c := (0 : ℝ))).prodMk hd.snd
  have hu : ∀ᶠ r in 𝓝 s, (p r).proj.2 ∈ X.cover i :=
    hc ((X.tube.isOpen i).mem_nhds hp)
  refine (X.tube.fixed.horizontal_iff_slice X.base X.hb X.symmetry i
    (p := Φ ∘ p) (q := Φ ∘ q) hd hq hu (Eventually.of_forall fun _ => rfl) ?_).symm
  apply Eventually.of_forall
  intro r
  unfold Tube.sliceLine
  have he := congrArg Prod.snd (product_center (X.product (p r)).2)
  change (X.product (q r)).2 = (X.product (p r)).2 at he
  change determinantCharacter V (((X.tube.fixed.sliceCore X.base X.hb).localTriv i (X.product (q r)).2).2) =
    determinantCharacter V (((X.tube.fixed.sliceCore X.base X.hb).localTriv i (X.product (p r)).2).2)
  rw [he]

variable {X} {Y : Collar.{r,l,u,v,m,j,a} V L b}

/-- Passing between cylinders only requires a derivative of the spatial
projection. Both real time parameters are arbitrary. -/
theorem cylinderHorizontal_map (p : X ⟶ Y) (i : X.Index) (j : Y.Index)
    (q : ℝ → ℝ × X.SliceSpace) (t : ℝ → ℝ) {s : ℝ}
    (hx : (q s).2.proj ∈ X.cover i) (hy : baseMap p (q s).2.proj ∈ Y.cover j)
    (hc : ContinuousAt (fun r => (q r).2.proj) s)
    (hd : DifferentiableAt ℝ (fun r => X.tube.chart i (q r).2.proj) s) :
    Y.cylinderHorizontal j (fun r => (t r,restriction p (q r).2)) s ↔
      X.cylinderHorizontal i q s := by
  let γ := fun r => X.center (q r).2
  have he : (fun r => Y.center (restriction p (q r).2)) = p.map ∘ γ :=
    funext fun r => (map_center p (q r).2).symm
  change Y.tube.horizontal Y.base Y.hb j (fun r => Y.center (restriction p (q r).2)) s ↔
    X.tube.horizontal X.base X.hb i γ s
  obtain ⟨d,_,_,h⟩ := baseMap_witness p
  rw [he, ← h]
  exact d.onStrip_horizontal X.base X.hb Y.base Y.hb i j γ s hx hy
    (continuousAt_const.prodMk_nhds hc) ((differentiableAt_const (c := (0 : ℝ))).prodMk hd)

/-- Every translated end chart preserves and reflects horizontality. -/
theorem endMap_horizontal (p : X ⟶ Y) (a : ℝ) (i : X.Index) (j : Y.Index) (q : ℝ → X.Total)
    {s : ℝ} (hx : (q s).proj.2 ∈ X.cover i) (hy : baseMap p (q s).proj.2 ∈ Y.cover j)
    (hc : ContinuousAt (fun r => (q r).proj.2) s)
    (hd : DifferentiableAt ℝ (X.tube.basePath X.base X.hb i q) s) :
    Y.cylinderHorizontal j ((endMap p a).partialHomeomorph ∘ q) s ↔
      X.tube.horizontal X.base X.hb i q s := by
  have he : (endMap p a).partialHomeomorph ∘ q = fun r =>
      (a + (q r).proj.1.val, restriction p (X.product (q r)).2) :=
    funext fun r => endMap_apply p a (q r)
  rw [he]
  exact (cylinderHorizontal_map p i j
    (fun r => ((q r).proj.1.val, (X.product (q r)).2)) (fun r => a + (q r).proj.1.val)
    hx hy hc hd.snd).trans (X.product_horizontal i q hx hc hd)

end Wormholes.PinPlus.PinC.Collar
