module

public import Wormholes.GermLocal

/-!
# Germ representatives from local inverse identities

For each map, take the interior of its continuity and left inverse locus.
Intersect this open set with the preimage of the corresponding open set
for the other map. The two restricted domains are exchanged exactly.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Set X} {T : Set Y} (f : X → Y) (g : Y → X)

/-- The open set where continuity and the left inverse identity hold locally. -/
def inverseLocus : Set X := interior {x | ContinuousAt f x ∧ g (f x) = x}

theorem inverseLocus_spec {x : X} (hx : x ∈ inverseLocus f g) :
    ContinuousAt f x ∧ g (f x) = x := interior_subset hx

theorem inverseLocus_mem {x : X}
    (hc : ∀ᶠ z in 𝓝 x, ContinuousAt f z) (hi : (g ∘ f) =ᶠ[𝓝 x] id) :
    x ∈ inverseLocus f g :=
  mem_interior_iff_mem_nhds.mpr (hc.and hi)

theorem inverseLocus_open : IsOpen (inverseLocus f g ∩ f ⁻¹' inverseLocus g f) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h : ContinuousAt f x := (inverseLocus_spec f g hx.1).1
  exact inter_mem (isOpen_interior.mem_nhds hx.1) (h.preimage_mem_nhds
    (isOpen_interior.mem_nhds hx.2))

theorem inverseLocus_maps : Set.MapsTo f (inverseLocus f g ∩ f ⁻¹' inverseLocus g f)
    (inverseLocus g f ∩ g ⁻¹' inverseLocus f g) := by
  intro x hx
  refine ⟨hx.2, ?_⟩
  change g (f x) ∈ inverseLocus f g
  rw [(inverseLocus_spec f g hx.1).2]
  exact hx.1

variable (hf : Set.MapsTo f S T) (hg : Set.MapsTo g T S)
  (cf : ∀ x ∈ S, ∀ᶠ z in 𝓝 x, ContinuousAt f z)
  (cg : ∀ y ∈ T, ∀ᶠ z in 𝓝 y, ContinuousAt g z)
  (li : ∀ x ∈ S, (g ∘ f) =ᶠ[𝓝 x] id)
  (ri : ∀ y ∈ T, (f ∘ g) =ᶠ[𝓝 y] id)

/-- The original functions, with open domains on which they are continuous inverses. -/
def inverseMap : Map S T where
  partialHomeomorph := {
    toFun := f
    invFun := g
    source := inverseLocus f g ∩ f ⁻¹' inverseLocus g f
    target := inverseLocus g f ∩ g ⁻¹' inverseLocus f g
    map_source' := inverseLocus_maps f g
    map_target' := inverseLocus_maps g f
    left_inv' := fun _ hx => (inverseLocus_spec f g hx.1).2
    right_inv' := fun _ hy => (inverseLocus_spec g f hy.1).2
    continuousOn_toFun := fun _ hx => (inverseLocus_spec f g hx.1).1.continuousWithinAt
    continuousOn_invFun := fun _ hy => (inverseLocus_spec g f hy.1).1.continuousWithinAt
    open_source := inverseLocus_open f g
    open_target := inverseLocus_open g f }
  source x hx := ⟨inverseLocus_mem f g (cf x hx) (li x hx),
    inverseLocus_mem g f (cg _ (hf hx)) (ri _ (hf hx))⟩
  target y hy := ⟨inverseLocus_mem g f (cg y hy) (ri y hy),
    inverseLocus_mem f g (cf _ (hg hy)) (li _ (hg hy))⟩
  maps := hf
  back := hg

@[simp] theorem inverseMap_partialHomeomorph :
    ((inverseMap f g hf hg cf cg li ri).partialHomeomorph : X → Y) = f := rfl

@[simp] theorem inverseMap_symm_partialHomeomorph :
    ((inverseMap f g hf hg cf cg li ri).partialHomeomorph.symm : Y → X) = g := rfl

end Wormholes.Spatial.Germ
