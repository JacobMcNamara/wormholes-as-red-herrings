module

public import Wormholes.GermCylinder
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Canonical time reflection of a covering of the cylinder

Lift the straight homotopy from the identity to time reflection.
At its midpoint every trajectory meets the lifted zero slice. Thus
agreement there determines a map over a prescribed base map by path
lifting, even for disconnected coverings and spatial slices.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
  {p : E → ℝ × X} (hp : IsCoveringMap p)

/-- Starting at each point of the covering, transport along the time axis
to the point of the base with opposite time coordinate. -/
def gaugePath : C(unitInterval × E, E) :=
  let H : C(unitInterval × E, ℝ × X) :=
    ⟨fun z => ((1 - 2 * (z.1 : ℝ)) * (p z.2).1, (p z.2).2),
      ((continuous_const.sub (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).mul
        (hp.continuous.comp continuous_snd).fst).prodMk (hp.continuous.comp continuous_snd).snd⟩
  hp.liftHomotopy H (ContinuousMap.id E) (fun x => by
    change ((1 - 2 * ((0 : unitInterval) : ℝ)) * (p x).1, (p x).2) = p x
    simp)

theorem gaugePath_proj (s : unitInterval) (x : E) :
    p (gaugePath hp (s, x)) = ((1 - 2 * (s : ℝ)) * (p x).1, (p x).2) := by
  unfold gaugePath
  exact congrFun (hp.liftHomotopy_lifts _ _ _) (s, x)

theorem gaugePath_start (x : E) : gaugePath hp (0, x) = x := by
  unfold gaugePath
  exact hp.liftHomotopy_zero _ _ _ x

theorem gaugePath_fixed (x : E) (hx : p x ∈ zero X) (s : unitInterval) :
    gaugePath hp (s, x) = x := by
  change (p x).1 = 0 at hx
  have h : (fun t => gaugePath hp (t, x)) = (fun _ : unitInterval => x) := by
    apply hp.eq_of_comp_eq
      ((gaugePath hp).continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const _ 0 (gaugePath_start hp x)
    funext t
    change p (gaugePath hp (t, x)) = p x
    rw [gaugePath_proj hp]
    exact Prod.ext (by simp [hx]) rfl
  exact congrFun h s

include hp in
/-- It suffices to compare lifts out of a cylinder covering on the zero slice. -/
theorem gaugeLift_ext {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F]
    {q : F → Y} (hq : IsCoveringMap q) {u v : E → F} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x, q (u x) = q (v x)) (hslice : ∀ x, p x ∈ zero X → u x = v x) :
    u = v := by
  funext x
  let γ : unitInterval → E := fun s => gaugePath hp (s, x)
  have hc : Continuous γ :=
    (gaugePath hp).continuous.comp (continuous_id.prodMk continuous_const)
  let m : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hm : p (γ m) ∈ zero X := by
    change (p (gaugePath hp (m, x))).1 = 0
    rw [gaugePath_proj hp]
    norm_num [m]
  have he := hq.eq_of_comp_eq (hu.comp hc) (hv.comp hc)
    (funext fun s => h (γ s)) m (hslice _ hm)
  simpa only [Function.comp_apply, γ, gaugePath_start] using congrFun he 0

def gaugeEndpoint : C(E, E) :=
  ⟨fun x => gaugePath hp (1, x),
    (gaugePath hp).continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem gaugeEndpoint_proj (x : E) :
    p (gaugeEndpoint hp x) = reflectionHomeomorph X (p x) := by
  change p (gaugePath hp (1, x)) = _
  rw [gaugePath_proj hp, reflectionHomeomorph_apply]
  norm_num

theorem gaugeEndpoint_square : Function.Involutive (gaugeEndpoint hp) := by
  have h : (gaugeEndpoint hp) ∘ (gaugeEndpoint hp) = id := by
    refine gaugeLift_ext hp hp ((gaugeEndpoint hp).continuous.comp (gaugeEndpoint hp).continuous)
      continuous_id (fun x => ?_) (fun x hx => ?_)
    · simp only [Function.comp_apply, gaugeEndpoint_proj, id_eq, reflectionHomeomorph_apply,
        neg_neg, Prod.mk.eta]
    · have hf : gaugeEndpoint hp x = x := gaugePath_fixed hp x hx 1
      rw [Function.comp_apply, hf, hf, id_eq]
  exact fun x => congrFun h x

/-- The unique lift of time reflection fixing every point over the slice. -/
def gaugeReflection : E ≃ₜ E where
  toFun := gaugeEndpoint hp
  invFun := gaugeEndpoint hp
  left_inv := gaugeEndpoint_square hp
  right_inv := gaugeEndpoint_square hp
  continuous_toFun := (gaugeEndpoint hp).continuous
  continuous_invFun := (gaugeEndpoint hp).continuous

theorem gaugeReflection_proj (x : E) :
    p (gaugeReflection hp x) = reflectionHomeomorph X (p x) :=
  gaugeEndpoint_proj hp x

theorem gaugeReflection_fixed (x : E) (hx : p x ∈ zero X) : gaugeReflection hp x = x :=
  gaugePath_fixed hp x hx 1

theorem gaugeReflection_square (x : E) : gaugeReflection hp (gaugeReflection hp x) = x :=
  gaugeEndpoint_square hp x

theorem gaugeReflection_unique {f : E → E} (hf : Continuous f)
    (hb : ∀ x, p (f x) = reflectionHomeomorph X (p x))
    (hw : ∀ x, p x ∈ zero X → f x = x) : f = gaugeReflection hp :=
  gaugeLift_ext hp hp hf (gaugeReflection hp).continuous
    (fun x => (hb x).trans (gaugeReflection_proj hp x).symm)
    (fun x hx => (hw x hx).trans (gaugeReflection_fixed hp x hx).symm)

end Wormholes.Spatial.Germ.Cylinder
