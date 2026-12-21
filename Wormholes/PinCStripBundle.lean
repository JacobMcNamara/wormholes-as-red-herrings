module

public import Wormholes.PinCStripTransport
public import Wormholes.PinPlusAtlasEquiv

/-!
# Bundle maps in time and on the central slice

The mixed transitions give continuous principal maps on both bundles.
The central one is a homeomorphism whenever the spatial base map is.
Conjugation by the two transport maps gives exactly the product of
the time inclusion with the map on the central slice.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

variable {V M VectorSpace ChartIndex M' E' J' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M] [TopologicalSpace M']
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {b b' : ℝ} {cover : ChartIndex → Set M} {U' : J' → Set M'}
  {coframes : TimeDependentCoframes V VectorSpace cover b} {coframes' : TimeDependentCoframes V E' U' b'}
    {h : b ≤ b'} {f : M → M'}
  (d : StripMap coframes coframes' h f)

local notation "stripMap" => stripBase h f
local notation "g" => d.atlas.change

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (base' : M' → J') (hb' : ∀ y, y ∈ U' (base' y))

local notation "collarCore" => coframes.core base hb
local notation "T'" => coframes'.core base' hb'
local notation "sliceCore" => coframes.fixed.sliceCore base hb
local notation "S'" => coframes'.fixed.sliceCore base' hb'
local notation "Ψ" => coframes.product base hb
local notation "Ψ'" => coframes'.product base' hb'


def onStrip : (collarCore).TotalSpace → (T').TotalSpace :=
  d.atlas.bundleMap (fun i => (coframes.isOpen i).preimage continuous_snd)
    (base ∘ Prod.snd) (fun p => hb p.2) coframes.cont
    (fun j => (coframes'.isOpen j).preimage continuous_snd)
    (base' ∘ Prod.snd) (fun p => hb' p.2) coframes'.cont

def onSlice : (sliceCore).TotalSpace → (S').TotalSpace :=
  d.atZero.bundleMap coframes.isOpen base hb coframes.fixed.sliceContinuous
    coframes'.isOpen base' hb' coframes'.fixed.sliceContinuous

local notation "onTimeStrip" => d.onStrip base hb base' hb'
local notation "onSlice" => d.onSlice base hb base' hb'

theorem continuous_onStrip : Continuous (onTimeStrip) :=
  d.atlas.continuous_bundleMap (fun i => (coframes.isOpen i).preimage continuous_snd)
    (base ∘ Prod.snd) (fun p => hb p.2) coframes.cont
    (fun j => (coframes'.isOpen j).preimage continuous_snd)
    (base' ∘ Prod.snd) (fun p => hb' p.2) coframes'.cont
    (continuous_stripBase h d.cont) d.local_cont

theorem continuous_onSlice : Continuous (onSlice) :=
  d.atZero.continuous_bundleMap coframes.isOpen base hb coframes.fixed.sliceContinuous
    coframes'.isOpen base' hb' coframes'.fixed.sliceContinuous d.cont d.continuous_atZero

def sliceEquiv (hf : IsHomeomorph f) : (sliceCore).TotalSpace ≃ₜ (S').TotalSpace :=
  d.atZero.bundleEquiv coframes.isOpen base hb coframes.fixed.sliceContinuous
    coframes'.isOpen base' hb' coframes'.fixed.sliceContinuous hf d.continuous_atZero

theorem sliceEquiv_apply (hf : IsHomeomorph f) (p : (sliceCore).TotalSpace) :
    d.sliceEquiv base hb base' hb' hf p = onSlice p := rfl

theorem onStrip_proj (p : (collarCore).TotalSpace) : (onTimeStrip p).proj = stripMap p.proj := rfl
theorem onSlice_proj (p : (sliceCore).TotalSpace) : (onSlice p).proj = f p.proj := rfl

theorem onStrip_local (i : ChartIndex) (j : J') (p : (collarCore).TotalSpace)
    (hx : p.proj.2 ∈ cover i) (hy : f p.proj.2 ∈ U' j) :
    (T').localTriv j (onTimeStrip p) = (stripMap p.proj, g i j p.proj * ((collarCore).localTriv i p).2) :=
  d.atlas.bundleMap_local (fun i => (coframes.isOpen i).preimage continuous_snd)
    (base ∘ Prod.snd) (fun p => hb p.2) coframes.cont
    (fun j => (coframes'.isOpen j).preimage continuous_snd)
    (base' ∘ Prod.snd) (fun p => hb' p.2) coframes'.cont i j p hx hy

theorem onSlice_local (i : ChartIndex) (j : J') (p : (sliceCore).TotalSpace)
    (hx : p.proj ∈ cover i) (hy : f p.proj ∈ U' j) :
    (S').localTriv j (onSlice p) =
      (f p.proj, d.atZero.change i j p.proj * ((sliceCore).localTriv i p).2) :=
  d.atZero.bundleMap_local coframes.isOpen base hb coframes.fixed.sliceContinuous
    coframes'.isOpen base' hb' coframes'.fixed.sliceContinuous i j p hx hy

theorem onStrip_act (p : (collarCore).TotalSpace) (k : pinC V) :
    onTimeStrip (coframes.act base hb p k) = coframes'.act base' hb' (onTimeStrip p) k :=
  d.atlas.bundleMap_act (fun i => (coframes.isOpen i).preimage continuous_snd)
    (base ∘ Prod.snd) (fun p => hb p.2) coframes.cont
    (fun j => (coframes'.isOpen j).preimage continuous_snd)
    (base' ∘ Prod.snd) (fun p => hb' p.2) coframes'.cont p k

theorem onSlice_act (p : (sliceCore).TotalSpace) (k : pinC V) :
    onSlice (coframes.fixed.sliceAct base hb p k) = coframes'.fixed.sliceAct base' hb' (onSlice p) k :=
  d.atZero.bundleMap_act coframes.isOpen base hb coframes.fixed.sliceContinuous
    coframes'.isOpen base' hb' coframes'.fixed.sliceContinuous p k

theorem onStrip_product (p : (collarCore).TotalSpace) :
    Ψ' (onTimeStrip p) = (widen h (Ψ p).1, onSlice (Ψ p).2) := by
  rw [product_apply, product_apply]
  let i := base p.proj.2
  let j := base' (f p.proj.2)
  let x := p.proj
  let k := (show pinC V from p.snd)
  change (widen h x.1, (⟨f x.2, coframes'.toSlice j (stripMap x) * (g i j x * k)⟩ : (S').TotalSpace)) =
    (widen h x.1, (⟨f x.2, d.atZero.change i j x.2 * (coframes.toSlice i x * k)⟩ : (S').TotalSpace))
  rw [← mul_assoc, d.transport i j x (hb _) (hb' _), mul_assoc]

theorem onStrip_center (p : (sliceCore).TotalSpace) :
    onTimeStrip (coframes.center base hb p) = coframes'.center base' hb' (onSlice p) := rfl

theorem onStrip_shift_source (a : ℝ) (p : (collarCore).TotalSpace)
    (hp : p ∈ (coframes.shift base hb a).source) :
    onTimeStrip p ∈ (coframes'.shift base' hb' a).source :=
  Ioo_subset_Ioo (neg_le_neg h) h ((coframes.shift_source base hb a p).mp hp)

theorem onStrip_shift (a : ℝ) (p : (collarCore).TotalSpace)
    (hp : p ∈ (coframes.shift base hb a).source) :
    onTimeStrip (coframes.shift base hb a p) = coframes'.shift base' hb' a (onTimeStrip p) := by
  apply (Ψ').injective
  rw [onStrip_product, product_shift, product_shift, onStrip_product]
  exact Prod.ext (widen_realTime h coframes.width coframes'.width ((coframes.shift_source base hb a p).mp
    hp)) rfl

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap
