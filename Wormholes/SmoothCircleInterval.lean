module

public import Wormholes.SmoothArcEnds

/-!
# Unit-interval parametrizations of embedded chart arcs

An arc's given embedding identifies its image with its parameter interval.
An affine change of coordinates normalizes that interval to `[0, 1]`.
No separation assumption on the ambient space is required.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.ChartArc

open Set Topology

variable {M : Type*} [TopologicalSpace M] (a : ChartArc M)

/-- The image of an embedded chart arc is homeomorphic to the unit interval. -/
def intervalHomeomorph : Set.range a.path ≃ₜ unitInterval :=
  a.embedding.toHomeomorph.symm.trans (iccHomeoI a.lo a.hi a.lt)

/-- The normalized parametrization of a chart arc. -/
def unitPath : C(unitInterval, M) :=
  a.path.comp ⟨(iccHomeoI a.lo a.hi a.lt).symm,
    (iccHomeoI a.lo a.hi a.lt).symm.continuous⟩

@[simp] theorem unitPath_apply (t : unitInterval) :
    a.unitPath t = a.path ((iccHomeoI a.lo a.hi a.lt).symm t) := rfl

@[simp] theorem unitPath_zero : a.unitPath 0 = a.left := by
  change a.path ((iccHomeoI a.lo a.hi a.lt).symm 0) = a.path _
  apply congrArg a.path
  apply Subtype.ext
  simp

@[simp] theorem unitPath_one : a.unitPath 1 = a.right := by
  change a.path ((iccHomeoI a.lo a.hi a.lt).symm 1) = a.path _
  apply congrArg a.path
  apply Subtype.ext
  simp

theorem unitPath_injective : Function.Injective a.unitPath :=
  a.embedding.injective.comp (iccHomeoI a.lo a.hi a.lt).symm.injective

theorem unitPath_range : Set.range a.unitPath = Set.range a.path :=
  (iccHomeoI a.lo a.hi a.lt).symm.surjective.range_comp a.path

/-- The normalized parametrization bundled with its endpoint identities. -/
def unitArc : Path a.left a.right where
  toContinuousMap := a.unitPath
  source' := a.unitPath_zero
  target' := a.unitPath_one

@[simp] theorem unitArc_apply (t : unitInterval) : a.unitArc t = a.unitPath t := rfl

theorem unitArc_injective : Function.Injective a.unitArc := a.unitPath_injective

theorem unitArc_range : Set.range a.unitArc = Set.range a.path := a.unitPath_range

@[simp] theorem intervalHomeomorph_path (t : Set.Icc a.lo a.hi) :
    a.intervalHomeomorph ⟨a.path t, ⟨t, rfl⟩⟩ = iccHomeoI a.lo a.hi a.lt t := by
  simp [intervalHomeomorph]

@[simp] theorem intervalHomeomorph_unitPath (t : unitInterval) :
    a.intervalHomeomorph ⟨a.unitPath t, ⟨(iccHomeoI a.lo a.hi a.lt).symm t, rfl⟩⟩ = t := by
  change a.intervalHomeomorph
    ⟨a.path ((iccHomeoI a.lo a.hi a.lt).symm t), _⟩ = t
  rw [a.intervalHomeomorph_path]
  exact (iccHomeoI a.lo a.hi a.lt).apply_symm_apply t

end Wormholes.SmoothOne.ChartArc
