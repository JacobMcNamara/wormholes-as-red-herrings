module

public import Wormholes.PinPairCycle
public import Wormholes.PinTransport
public import Wormholes.PartitionFunction

/-!
# The partition function on disjoint unions of circles

In the finite example we classify each circle by its holonomy s = ±1.
For a closed spacetime M, ζ(M) is the product of −s over its components.
We first compute this sign in ℤ, then view it as a complex number.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

variable {α : Type*} [Fintype α] [DecidableEq α]

open Equiv

/-- A closed diagram is a finite multiset of circles, each retaining
its two-valued holonomy. Disjoint union adds the two multisets. -/
def Circles := Multiplicative (Multiset ℤˣ)

namespace Circles

instance : CommMonoid Circles := inferInstanceAs (CommMonoid (Multiplicative (Multiset ℤˣ)))
instance : Star Circles := ⟨id⟩
instance : TopologicalSpace Circles := ⊥
instance : DiscreteTopology Circles := ⟨rfl⟩

def single (s : ℤˣ) : Circles := Multiplicative.ofAdd {s}

/-- The product of −s over all circle components of holonomy s. -/
def partitionSign (M : Circles) : ℤ :=
  ((Multiplicative.toAdd M : Multiset ℤˣ).map (fun s : ℤˣ => -(s : ℤ))).prod

@[simp] theorem partitionSign_one : partitionSign 1 = 1 := by
  change ((0 : Multiset ℤˣ).map (fun s : ℤˣ => -(s : ℤ))).prod = 1
  simp

@[simp] theorem partitionSign_mul (M N : Circles) : partitionSign (M*N) = partitionSign M * partitionSign N := by
  change (((Multiplicative.toAdd M : Multiset ℤˣ) + Multiplicative.toAdd N).map
    (fun s : ℤˣ => -(s : ℤ))).prod = _
  erw [Multiset.map_add, Multiset.prod_add]
  rfl

@[simp] theorem partitionSign_single (s : ℤˣ) : partitionSign (single s) = -(s : ℤ) := by
  change (({s} : Multiset ℤˣ).map (fun s : ℤˣ => -(s : ℤ))).prod = _
  simp

/-- The partition function of the signed interval example. A periodic
circle contributes −1 and an antiperiodic circle contributes +1. -/
def ζ : Circles →⋆* ℂ where
  toFun M := (partitionSign M : ℂ)
  map_one' := by simp
  map_mul' M N := by simp
  map_star' M := by change (partitionSign M : ℂ) = star (partitionSign M : ℂ); simp

@[simp] theorem ζ_apply (M : Circles) : ζ M = (partitionSign M : ℂ) := rfl

@[simp] theorem periodic : ζ (single 1) = -1 := by simp
@[simp] theorem antiperiodic : ζ (single (-1)) = 1 := by simp

end Circles

namespace Pairing

/-- An enumeration of the alternating circles obtained from two matchings
on the same boundary. The permutation advances by two interval edges. -/
structure Walk (pairing₁ pairing₂ : Pairing α) where
  leftReindex : Perm (α × Bool)
  rightReindex : Perm (α × Bool)
  step : Perm α
  left : SignedReindex pairing₁.order leftReindex
  right : SignedReindex pairing₂.order rightReindex
  meet : ∀ i, rightReindex (i,false) = leftReindex (i,true)
  next : ∀ i, rightReindex (i,true) = leftReindex (step i,false)

theorem walk_nonempty (pairing₁ pairing₂ : Pairing α) : Nonempty (Walk pairing₁ pairing₂) := by
  obtain ⟨u,v,τ,hu,hv,hf,ht⟩ := exists_alternating pairing₁.order pairing₂.order
  exact ⟨⟨u,v,τ,hu,hv,hf,ht⟩⟩

theorem value_signed {pairing₁ : Pairing α} {u : Perm (α × Bool)} (hu : SignedReindex pairing₁.order u) :
    pairing₁.value u = pairing₁.phase := by
  obtain ⟨σ,r,rfl⟩ := hu
  exact pairing₁.value_reindex _ σ r fun i b => by rw [Perm.mul_apply, paired_apply]

end Pairing

end Wormholes.PinPair
