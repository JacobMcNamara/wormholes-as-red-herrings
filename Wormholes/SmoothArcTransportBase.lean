module

public import Wormholes.SmoothCutsArc
public import Wormholes.SmoothTransport

/-! # Canonical traversal and relative homotopies inside an embedded arc -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.ChartArc

open Set Topology

variable {M : Type*} [TopologicalSpace M]

/-- Affine traversal between two parameter values of an embedded arc. -/
def between (a : ChartArc M) (u v : Icc a.lo a.hi) : Path (a.path u) (a.path v) :=
  (show Path u v from
    { toFun := Icc.convexComb u v
      continuous_toFun := Icc.continuous_convexComb u v
      source' := Icc.convexComb_zero u v
      target' := Icc.convexComb_one u v }).map a.path.continuous

@[simp] theorem between_apply (a : ChartArc M) (u v : Icc a.lo a.hi)
    (t : unitInterval) : a.between u v t = a.path (Icc.convexComb u v t) := rfl

/-- The canonical path from the left endpoint to the right endpoint. -/
def traverse (a : ChartArc M) : Path a.left a.right :=
  a.between ⟨a.lo, le_rfl, a.lt.le⟩ ⟨a.hi, a.lt.le, le_rfl⟩

theorem between_range (a : ChartArc M) (u v : Icc a.lo a.hi) :
    Set.range (a.between u v) ⊆ Set.range a.path := by
  rintro _ ⟨t, rfl⟩
  exact ⟨_, rfl⟩

theorem traverse_range (a : ChartArc M) : Set.range a.traverse ⊆ Set.range a.path :=
  a.between_range _ _

/-- Any two paths in the range of an embedded interval are homotopic relative
to their endpoints. This uses contractibility of the interval, without any
connectedness or separation assumption on the ambient space. -/
theorem paths_homotopic (a : ChartArc M) {x y : M} (γ δ : Path x y)
    (hγ : Set.range γ ⊆ Set.range a.path)
    (hδ : Set.range δ ⊆ Set.range a.path) : γ.Homotopic δ := by
  let : ContractibleSpace (Icc a.lo a.hi) :=
    (convex_Icc a.lo a.hi).contractibleSpace ⟨a.lo, le_rfl, a.lt.le⟩
  let : ContractibleSpace (Set.range a.path) :=
    a.embedding.toHomeomorph.contractibleSpace_iff.mp inferInstance
  have hx : x ∈ Set.range a.path := hγ ⟨0, γ.source⟩
  have hy : y ∈ Set.range a.path := hγ ⟨1, γ.target⟩
  let γ' : Path (⟨x, hx⟩ : Set.range a.path) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨γ t, hγ ⟨t, rfl⟩⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  let δ' : Path (⟨x, hx⟩ : Set.range a.path) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨δ t, hδ ⟨t, rfl⟩⟩
      continuous_toFun := δ.continuous.subtype_mk _
      source' := Subtype.ext δ.source
      target' := Subtype.ext δ.target }
  exact (SimplyConnectedSpace.paths_homotopic γ' δ').map
    ⟨Subtype.val, continuous_subtype_val⟩

end Wormholes.SmoothOne.ChartArc
