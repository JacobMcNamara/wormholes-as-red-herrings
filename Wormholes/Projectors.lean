module
public import Wormholes.VonNeumannCategory
public import Wormholes.MultiplierProduct

/-!
# Projectors in 𝒜_A and the order on them (§7.3)

A member of the von Neumann algebra 𝒜_A acts on every ℋ_{A ⊔ X̄}.
Lean writes the equations for a projector in each of these Hilbert spaces.
The condition `InBicommutant` says that this family is a single element
of 𝒞_BU^vN(A → A), as in Definition 7.2.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C X : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)


/-- P ∈ 𝒜_A with P² = P = P†. -/
structure IsProjector (leftFamily₁ : bordisms.LeftFamily partitionFunction A A) : Prop where
  mem : InBicommutant partitionFunction traceFolds leftFamily₁
  idem : ∀ X x, leftFamily₁ X (leftFamily₁ X x) = leftFamily₁ X x
  self : ∀ X, (leftFamily₁ X).adjoint = leftFamily₁ X

variable {partitionFunction traceFolds} {leftFamily₂ leftFamily₃ leftFamily₄ :
  bordisms.LeftFamily partitionFunction A A}

/-- P ≤ Q, written QP = P. For projectors this is equivalent to PQ = P. -/
def Under (leftFamily₂ leftFamily₃ : bordisms.LeftFamily partitionFunction A A) : Prop := ∀ X x,
    leftFamily₃ X (leftFamily₂ X x) = leftFamily₂ X x

def Orthogonal (leftFamily₂ leftFamily₃ : bordisms.LeftFamily partitionFunction A A) : Prop := ∀ X x,
    leftFamily₂ X (leftFamily₃ X x) = 0

/-- A nonzero projector P such that any nonzero projector Q ≤ P equals P. -/
def MinimalProjector (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (leftFamily₂ : bordisms.LeftFamily partitionFunction A A) : Prop :=
  IsProjector partitionFunction traceFolds leftFamily₂ ∧ leftFamily₂ ≠ 0 ∧
    ∀ leftFamily₃, IsProjector partitionFunction traceFolds leftFamily₃ → Under leftFamily₃ leftFamily₂ →
      leftFamily₃ ≠ 0 → leftFamily₃ = leftFamily₂

theorem Under.trans (h : Under leftFamily₂ leftFamily₃) (g : Under leftFamily₃ leftFamily₄) :
    Under leftFamily₂ leftFamily₄ := by
  intro X x
  rw [← h X x, g]

theorem IsProjector.under_self (hp : IsProjector partitionFunction traceFolds leftFamily₂) :
    Under leftFamily₂ leftFamily₂ := hp.idem

theorem Under.reverse (h : Under leftFamily₂ leftFamily₃) (hp : IsProjector partitionFunction traceFolds
    leftFamily₂)
    (hq : IsProjector partitionFunction traceFolds leftFamily₃) (X : Obj)
      (x : bordisms.HSHom partitionFunction X A) :
    leftFamily₂ X (leftFamily₃ X x) = leftFamily₂ X x := by
  have e : (leftFamily₃ X).comp (leftFamily₂ X) = leftFamily₂ X := ContinuousLinearMap.ext (h X)
  have a := congrArg ContinuousLinearMap.adjoint e
  rw [ContinuousLinearMap.adjoint_comp, hp.self, hq.self] at a
  exact DFunLike.congr_fun a x

theorem Under.antisymm (h : Under leftFamily₂ leftFamily₃) (g : Under leftFamily₃ leftFamily₂)
    (hp : IsProjector partitionFunction traceFolds leftFamily₂)
    (hq : IsProjector partitionFunction traceFolds leftFamily₃) : leftFamily₂ = leftFamily₃ := by
  funext X
  ext x
  exact (h.reverse hp hq X x).symm.trans (g X x)

theorem Orthogonal.symm (h : Orthogonal leftFamily₂ leftFamily₃) (hp : IsProjector partitionFunction traceFolds
    leftFamily₂)
    (hq : IsProjector partitionFunction traceFolds leftFamily₃) : Orthogonal leftFamily₃ leftFamily₂ := by
  intro X x
  have e : (leftFamily₂ X).comp (leftFamily₃ X) = 0 := ContinuousLinearMap.ext (h X)
  have a := congrArg ContinuousLinearMap.adjoint e
  rw [ContinuousLinearMap.adjoint_comp, hp.self, hq.self, map_zero] at a
  exact DFunLike.congr_fun a x

theorem IsProjector.sub (hp : IsProjector partitionFunction traceFolds leftFamily₂)
    (hq : IsProjector partitionFunction traceFolds leftFamily₃)
    (h : Under leftFamily₃ leftFamily₂) : IsProjector partitionFunction traceFolds (leftFamily₂ -
      leftFamily₃) := by
  constructor
  · exact (vNHom partitionFunction traceFolds A A).sub_mem hp.mem hq.mem
  · intro X x
    simp only [Pi.sub_apply, sub_apply, map_sub, hp.idem, hq.idem, h X x, h.reverse hq hp]
    simp
  · intro X
    simp only [Pi.sub_apply, map_sub, hp.self, hq.self]

theorem Under.sub_under (h : Under leftFamily₃ leftFamily₂) (hp : IsProjector partitionFunction traceFolds
    leftFamily₂) : Under (leftFamily₂ - leftFamily₃) leftFamily₂ := by
  intro X x
  simp only [Pi.sub_apply, sub_apply, map_sub, hp.idem, h X x]

theorem Under.orthogonal_sub (h : Under leftFamily₃ leftFamily₂) (hp : IsProjector partitionFunction traceFolds
    leftFamily₂)
    (hq : IsProjector partitionFunction traceFolds leftFamily₃) : Orthogonal leftFamily₃ (leftFamily₂ -
      leftFamily₃) := by
  intro X x
  simp only [Pi.sub_apply, sub_apply, map_sub, h.reverse hq hp, hq.idem, sub_self]

theorem Orthogonal.under_left (h : Orthogonal leftFamily₂ leftFamily₃) (g : Under leftFamily₄ leftFamily₃) :
    Orthogonal leftFamily₂ leftFamily₄ := by
  intro X x
  rw [← g X x, h]

theorem Orthogonal.ne_of_nonzero (h : Orthogonal leftFamily₂ leftFamily₃)
    (hp : IsProjector partitionFunction traceFolds leftFamily₂) (hne : leftFamily₂ ≠ 0) :
      leftFamily₂ ≠ leftFamily₃ := by
  rintro rfl
  apply hne
  funext X
  ext x
  exact (hp.idem X x).symm.trans (h X x)

end Wormholes.TracePairingData
