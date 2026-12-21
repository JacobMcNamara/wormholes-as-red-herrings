module

public import Wormholes.PinCTimeConnection
public import Wormholes.PinCTimeHorizontal

/-!
# Uniqueness of paths in a Pinᶜ tube

Equality of frame and line paths gives equality in the joint projection.
On an interval the common initial lift selects the same sheet throughout
the path, even if the selected chart at the base point varies with time.
-/

public section

namespace Wormholes.PinPlus.PinC.Tube

open Wormholes.Spatial.Germ.Cylinder

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}
  (c : Tube V VectorSpace cover b) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "collarCore" => c.core base hb
local notation "t₀" => zeroTime c.width

theorem continuous_path_coord (i : ChartIndex) (f : Times b → (collarCore).TotalSpace) (hf : Continuous f)
    (hi : ∀ t, (f t).proj.2 ∈ cover i) :
    Continuous (fun t => ((collarCore).localTriv i (f t)).2) :=
  (((collarCore).localTriv i).continuousOn.comp_continuous hf hi).snd

theorem path_unique (i : ChartIndex) (f g : Times b → (collarCore).TotalSpace)
    (hf : Continuous f) (hg : Continuous g)
    (hproj : ∀ t, (f t).proj = (g t).proj) (hi : ∀ t, (f t).proj.2 ∈ cover i)
    (hframe : ∀ t, frame V (((collarCore).localTriv i (f t)).2) = frame V (((collarCore).localTriv i (g t)).2))
    (hline : ∀ t, determinantCharacter V (((collarCore).localTriv i (f t)).2) = determinantCharacter V
      (((collarCore).localTriv i (g t)).2))
    (h₀ : f (t₀) = g (t₀)) : f = g := by
  have hi' (t : Times b) : (g t).proj.2 ∈ cover i := by rw [← hproj t]; exact hi t
  have : PreconnectedSpace (Times b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have he := project_covering.eq_of_comp_eq (c.continuous_path_coord base hb i f hf hi)
    (c.continuous_path_coord base hb i g hg hi')
    (funext fun t => Prod.ext (hframe t) (hline t)) (t₀) (by rw [h₀])
  funext t
  exact ((collarCore).localTriv i).injOn (hi t) (hi' t) (Prod.ext (hproj t) (congrFun he t))

/-- Once the line transport and constant frame have been verified,
the path through the chosen lift at time zero is the canonical one. -/
theorem path_eq_parallelTransportTo (i : ChartIndex) (f : Times b → (collarCore).TotalSpace) (hf : Continuous f)
    (hproj : ∀ t, (f t).proj = (t, (f (t₀)).proj.2)) (hi : (f (t₀)).proj.2 ∈ cover i)
    (hframe : ∀ t, frame V (((collarCore).localTriv i (f t)).2) =
      frame V (((collarCore).localTriv i (f (t₀))).2))
    (hline : ∀ t, determinantCharacter V (((collarCore).localTriv i (f t)).2) =
      timePhase (c.connectionForm i) (inChart (c.chart i) (f (t₀)).proj)
        (t.val, c.chart i (f (t₀)).proj.2) * determinantCharacter V (((collarCore).localTriv i (f (t₀))).2)) :
    f = c.parallelTransportTo base hb (f (t₀)) := by
  refine c.path_unique base hb i f _ hf
    ((c.continuous_parallelTransportTo base hb).comp (continuous_const.prodMk continuous_id))
    hproj (fun t => by rw [hproj t]; exact hi) ?_ ?_ ?_
  · exact fun t => (hframe t).trans (c.parallelTransportTo_frame base hb i _ t hi).symm
  · exact fun t => (hline t).trans (c.parallelTransportTo_line base hb i _ t hi).symm
  · have ht : (f (t₀)).proj.1 = t₀ := congrArg Prod.fst (hproj (t₀))
    exact ((c.parallelTransportTo_self base hb (f (t₀))).symm).trans
      (congrArg (c.parallelTransportTo base hb (f (t₀))) ht)

end Wormholes.PinPlus.PinC.Tube
