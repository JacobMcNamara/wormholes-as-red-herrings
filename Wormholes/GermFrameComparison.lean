module

public import Wormholes.GermFrameNeighborhood
public import Wormholes.GermFrameAlong

/-!
# Comparing neighborhood presentations of the same local system

The identity in the given coordinates on the support extends uniquely
as a germ of changes of frame. Multiplication and inverse of these
changes obey the expected identities near the support, independently
of how the functions are extended away from it.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.FrameGerm

open Filter Set
open scoped Topology

universe u w

variable {G : Type w} [Group G] {X : Type u} [TopologicalSpace X]
  {K : Set X} {c d e : X → X → G} {a b t : X → G} {x : X}

theorem Matches.comp (h : Matches c d a x) (k : Matches d e b x) :
    Matches c e (fun y => b y * a y) x := by
  filter_upwards [h, k] with y hy ky
  rw [← mul_assoc, ky, mul_assoc, hy, ← mul_assoc]

theorem Matches.inv (h : Matches c d a x) : Matches d c (fun y => (a y)⁻¹) x := by
  filter_upwards [h] with y hy
  apply mul_left_cancel (a := a y)
  rw [← mul_assoc, ← hy, mul_inv_cancel_right, mul_inv_cancel_left]

/-- A frame change which restricts to the identity at the support. -/
def Comparison (K : Set X) (c d : X → X → G) (b : X → G) : Prop :=
  (∀ y ∈ K, b y = 1) ∧ (∀ y ∈ K, Matches c d b y)

theorem Comparison.unique (h : Comparison K c d a) (k : Comparison K c d b) :
    a =ᶠ[𝓝ˢ K] b := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro y hy
  exact (h.2 y hy).unique (k.2 y hy) ((h.1 y hy).trans (k.1 y hy).symm)

theorem Comparison.refl (K : Set X) (c : X → X → G) :
    Comparison K c c (fun _ => 1) :=
  ⟨fun _ _ => rfl, fun _ _ => Eventually.of_forall fun _ => (mul_one _).trans (one_mul _).symm⟩

theorem Comparison.comp (h : Comparison K c d a) (k : Comparison K d e b) :
    Comparison K c e (fun y => b y * a y) :=
  ⟨fun y hy => by simp only [k.1 y hy, h.1 y hy, mul_one],
    fun y hy => (h.2 y hy).comp (k.2 y hy)⟩

theorem Comparison.inv (h : Comparison K c d a) :
    Comparison K d c (fun y => (a y)⁻¹) :=
  ⟨fun y hy => by simp only [h.1 y hy, inv_one], fun y hy => (h.2 y hy).inv⟩

theorem Comparison.comp_eq (h : Comparison K c d a) (k : Comparison K d e b)
    (r : Comparison K c e t) : (fun y => b y * a y) =ᶠ[𝓝ˢ K] t :=
  (h.comp k).unique r

theorem Comparison.inv_eq (h : Comparison K c d a) (k : Comparison K d c b) :
    (fun y => (a y)⁻¹) =ᶠ[𝓝ˢ K] b :=
  h.inv.unique k

variable [T2Space X] [RegularSpace X] {P : LocalSystem G K}

/-- Extend the identity of the support bundle to a unique comparison germ. -/
theorem exists_comparison (hk : IsCompact K) (hc : Presents K c P) (hd : Presents K d P) :
    ∃ b : X → G, (∀ y ∈ K, b y = 1) ∧ (∀ y ∈ K, Matches c d b y) ∧
      ∀ b' : X → G, (∀ y ∈ K, b' y = 1) → (∀ y ∈ K, Matches c d b' y) → b =ᶠ[𝓝ˢ K] b' := by
  obtain ⟨b, hb, hm⟩ := extend_along hk hc hd id (fun _ hx => hx)
    (fun _ _ => Eventually.of_forall fun _ => continuousAt_id) (LocalSystem.identity P)
  have h : Comparison K c d b := ⟨fun y hy => hb ⟨y, hy⟩, hm⟩
  exact ⟨b, h.1, h.2, fun _ hb' hm' => h.unique ⟨hb', hm'⟩⟩

/-- A representative of the comparison germ. -/
def comparison (hk : IsCompact K) (hc : Presents K c P) (hd : Presents K d P) : X → G :=
  (exists_comparison hk hc hd).choose

theorem comparison_spec (hk : IsCompact K) (hc : Presents K c P) (hd : Presents K d P) :
    Comparison K c d (comparison hk hc hd) :=
  ⟨(exists_comparison hk hc hd).choose_spec.1, (exists_comparison hk hc hd).choose_spec.2.1⟩

theorem comparison_comp (hk : IsCompact K) (hc : Presents K c P) (hd : Presents K d P)
    (he : Presents K e P) :
    (fun y => comparison hk hd he y * comparison hk hc hd y) =ᶠ[𝓝ˢ K] comparison hk hc he :=
  (comparison_spec hk hc hd).comp_eq (comparison_spec hk hd he) (comparison_spec hk hc he)

theorem comparison_inv (hk : IsCompact K) (hc : Presents K c P) (hd : Presents K d P) :
    (fun y => (comparison hk hc hd y)⁻¹) =ᶠ[𝓝ˢ K] comparison hk hd hc :=
  (comparison_spec hk hc hd).inv_eq (comparison_spec hk hd hc)

theorem comparison_self (hk : IsCompact K) (hc : Presents K c P) :
    comparison hk hc hc =ᶠ[𝓝ˢ K] fun _ => 1 :=
  (comparison_spec hk hc hc).unique (Comparison.refl K c)

end Wormholes.Spatial.Germ.FrameGerm
