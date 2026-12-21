module

public import Wormholes.SmoothGlueMate
public import Wormholes.SmoothFrameBoundary

/-! # Descending a reference direction through compatible boundary gluing -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Glue

open Set Topology
open scoped Classical

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {B : Set M} {C : Set N} {a b : B} (gluing : Glue B C a b)

/-- Opposite reference labels at the glued endpoints give a reference on
the remaining boundary, by retaining the original labels. -/
def reference {h : Classified B} (k : Classified C) (u : Reference h)
    (hu : u.side a ≠ u.side b) : Reference k where
  side x := u.side (gluing.boundaryEmbedding x)
  opposite x := by
    by_cases hl : h.mate (gluing.boundaryEmbedding x) = a
    · rw [gluing.mate_left h k x hl, u.opposite]
      have hx : u.side a = !(u.side (gluing.boundaryEmbedding x)) :=
        (congrArg u.side hl).symm.trans (u.opposite (gluing.boundaryEmbedding x))
      have hab : u.side b = !(u.side a) := Bool.eq_not_iff.mpr hu.symm
      rw [hab, hx, Bool.not_not]
    · by_cases hr : h.mate (gluing.boundaryEmbedding x) = b
      · rw [gluing.mate_right h k x hr, u.opposite]
        have hx : u.side b = !(u.side (gluing.boundaryEmbedding x)) :=
          (congrArg u.side hr).symm.trans (u.opposite (gluing.boundaryEmbedding x))
        have hab : u.side a = !(u.side b) := Bool.eq_not_iff.mpr hu
        rw [hab, hx, Bool.not_not]
      · rw [gluing.mate_other h k x hl hr]
        exact u.opposite (gluing.boundaryEmbedding x)

@[simp] theorem reference_side {h : Classified B} (k : Classified C) (u : Reference h)
    (hu : u.side a ≠ u.side b) (x : C) :
    (gluing.reference k u hu).side x = u.side (gluing.boundaryEmbedding x) := rfl

end Wormholes.SmoothOne.Glue
