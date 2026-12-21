module

public import Wormholes.PinCStripGerm
public import Wormholes.PinCStripCompose

/-!
# Composition on the bundle, slice and germ

The chosen intermediate chart disappears from the induced functions
and germs. The identity chart change is given by the original
transition functions on overlaps.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

open Filter
open scoped Topology

open Wormholes.Spatial.Germ
open Set

open scoped Topology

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

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (base' : M' → J') (hb' : ∀ x, x ∈ U' (base' x))
  (base'' : M'' → J'') (hb'' : ∀ x, x ∈ U'' (base'' x))

local notation "collarCore" => coframes.core base hb
local notation "sliceCore" => coframes.fixed.sliceCore base hb
local notation "onTimeStrip" => d.onStrip base hb base' hb'
local notation "onSlice" => d.onSlice base hb base' hb'
local notation "P'" => e.onStrip base' hb' base'' hb''
local notation "Q'" => e.onSlice base' hb' base'' hb''
local notation "D" => d.comp e base' hb'


theorem comp_onStrip (p : (collarCore).TotalSpace) :
    (D).onStrip base hb base'' hb'' p = P' (onTimeStrip p) := by
  let x := p.proj
  let k := (show pinC V from p.snd)
  let i := base x.2
  let l := base' (f x.2)
  let j := base'' (f' (f x.2))
  exact congrArg (fun u : pinC V => (⟨stripBase (h.trans h') (f' ∘ f) x,u⟩ :
    (c''.core base'' hb'').TotalSpace))
    (mul_assoc (e.atlas.change l j (stripBase h f x)) (d.atlas.change i l x) k)

theorem comp_onSlice (p : (sliceCore).TotalSpace) :
    (D).onSlice base hb base'' hb'' p = Q' (onSlice p) := by
  let x := p.proj
  let k := (show pinC V from p.snd)
  let i := base x
  let l := base' (f x)
  let j := base'' (f' (f x))
  exact congrArg (fun u : pinC V => (⟨f' (f x),u⟩ : (c''.fixed.sliceCore base'' hb'').TotalSpace))
    (mul_assoc (e.atZero.change l j (f x)) (d.atZero.change i l x) k)

theorem comp_germ (hf : IsHomeomorph f) (hf' : IsHomeomorph f') :
    (D).germ base hb base'' hb'' (hf'.comp hf) =
      (d.germ base hb base' hb' hf).trans (e.germ base' hb' base'' hb'' hf') := by
  apply Arrow.mk_eq.mpr
  intro _ _
  refine Eventually.of_forall fun p => ?_
  change (D).stripChart base hb base'' hb'' (hf'.comp hf) p =
    e.stripChart base' hb' base'' hb'' hf' (d.stripChart base hb base' hb' hf p)
  rw [stripChart_apply, stripChart_apply, stripChart_apply, comp_onStrip]

theorem comp_independent (other : M' → J') (hother : ∀ x, x ∈ U' (other x)) :
    (D).onStrip base hb base'' hb'' = (d.comp e other hother).onStrip base hb base'' hb'' := by
  funext p
  let x := p.proj
  let j := base'' (f' (f x.2))
  let i := base x.2
  have he := d.product_independent e i (base' (f x.2)) (other (f x.2)) j x
    (hb _) (hb' _) (hother _) (hb'' _)
  exact congrArg (fun u : pinC V => (⟨stripBase (h.trans h') (f' ∘ f) x,
    u * (show pinC V from p.snd)⟩ : (c''.core base'' hb'').TotalSpace)) he

def identity (coframes : TimeDependentCoframes V VectorSpace cover b) : StripMap coframes coframes le_rfl
    id where
  cont := continuous_id
  atlas := {
    change := coframes.atlas.transition
    compat i j k l p hi hj hk hl := by
      exact (coframes.atlas.transition_comp i k l p hi hk hl).trans
        (coframes.atlas.transition_comp i j l p hi hj hl).symm
  }
  local_cont := coframes.cont
  spatial i j x hi hj := coframes.spatial_change i j x ⟨hi,hj⟩
  tangent i j p hi hj := coframes.frame_change i j p ⟨hi,hj⟩
  connection i j p s u v hi hj hc hu hv := coframes.overlap i j p s u v ⟨hi,hj⟩ hc hu hv

theorem identity_onStrip (p : (collarCore).TotalSpace) :
    (identity coframes).onStrip base hb base hb p = p := by
  let k := (show pinC V from p.snd)
  change (⟨p.proj,coframes.atlas.transition (base p.proj.2) (base p.proj.2) p.proj * k⟩ :
    (collarCore).TotalSpace) = _
  rw [coframes.atlas.transition_self _ p.proj (hb _), one_mul]

theorem identity_onSlice (p : (sliceCore).TotalSpace) :
    (identity coframes).onSlice base hb base hb p = p := by
  let k := (show pinC V from p.snd)
  let x := (zeroTime coframes.width,p.proj)
  change (⟨p.proj,coframes.atlas.transition (base p.proj) (base p.proj) x * k⟩ : (sliceCore).TotalSpace) = _
  rw [coframes.atlas.transition_self _ x (hb _), one_mul]

theorem identity_germ (hf : IsHomeomorph (id : M → M)) :
    (identity coframes).germ base hb base hb hf = Arrow.refl _ := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun p =>
    ((identity coframes).germMap_apply base hb base hb hf p).trans (identity_onStrip base hb p)

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap
