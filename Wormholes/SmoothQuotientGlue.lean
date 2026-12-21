module

public import Wormholes.SmoothQuotient

/-! # The retained boundary of the two-point quotient -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.TwoPointQuotient

open Set Topology

variable {M : Type*}

/-- The boundary points other than the two that are identified. -/
def remaining (B : Set M) (a b : B) : Set B := {x | x ≠ a ∧ x ≠ b}

/-- The target boundary is precisely the image of the retained source boundary. -/
def boundary (B : Set M) (a b : B) : Set (Space a.val b.val) :=
  Set.range (fun x : remaining B a b => map a.val b.val x.val.val)

theorem remaining_injective (B : Set M) (a b : B) :
    Function.Injective (fun x : remaining B a b => map a.val b.val x.val.val) := by
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  rcases (map_eq a.val b.val x.val.val y.val.val).mp he with he | he | he
  · exact he
  · exact (x.property.1 (Subtype.ext he.1)).elim
  · exact (x.property.2 (Subtype.ext he.1)).elim

/-- Each retained boundary point has exactly one representative in the old boundary. -/
def boundaryEquiv (B : Set M) (a b : B) : remaining B a b ≃ boundary B a b :=
  Equiv.ofInjective _ (remaining_injective B a b)

@[simp] theorem boundaryEquiv_apply (B : Set M) (a b : B) (x : remaining B a b) :
    (boundaryEquiv B a b x).val = map a.val b.val x.val.val := rfl

def boundaryEmbedding (B : Set M) (a b : B) : boundary B a b ↪ B where
  toFun x := ((boundaryEquiv B a b).symm x).val
  inj' := by
    intro x y he
    apply (boundaryEquiv B a b).symm.injective
    exact Subtype.ext he

theorem boundaryEmbedding_range (B : Set M) (a b : B) (x : B) :
    x ∈ Set.range (boundaryEmbedding B a b) ↔ x ≠ a ∧ x ≠ b := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ((boundaryEquiv B a b).symm y).property
  · intro hx
    refine ⟨boundaryEquiv B a b ⟨x,hx⟩,?_⟩
    exact congrArg Subtype.val ((boundaryEquiv B a b).symm_apply_apply ⟨x,hx⟩)

@[simp] theorem map_boundaryEmbedding (B : Set M) (a b : B) (x : boundary B a b) :
    map a.val b.val (boundaryEmbedding B a b x).val = x.val :=
  Equiv.apply_ofInjective_symm (remaining_injective B a b) x

variable [TopologicalSpace M]

/-- The canonical continuous gluing of two distinct boundary points. -/
def glue (B : Set M) (a b : B) (hne : a ≠ b) : Glue B (boundary B a b) a b where
  ne := hne
  quotientMap := map a.val b.val
  cont := continuous_map a.val b.val
  onto := onto a.val b.val
  fiber := map_eq a.val b.val
  boundaryEmbedding := boundaryEmbedding B a b
  keep := boundaryEmbedding_range B a b
  boundary := map_boundaryEmbedding B a b

@[simp] theorem glue_f (B : Set M) (a b : B) (hne : a ≠ b) :
    (glue B a b hne).quotientMap = map a.val b.val := rfl

@[simp] theorem glue_boundaryEmbedding (B : Set M) (a b : B) (hne : a ≠ b) :
    (glue B a b hne).boundaryEmbedding = boundaryEmbedding B a b := rfl

end Wormholes.SmoothOne.TwoPointQuotient
