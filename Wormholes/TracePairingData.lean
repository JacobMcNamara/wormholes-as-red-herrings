module

public import Wormholes.PartitionFunction
public import Wormholes.StateKernel
public import Wormholes.TraceInequality

/-!
# From 𝓧-bordisms to the Hilbert–Schmidt category (§§5.1, 7.1–7.2)

For N : A ⟶ B, distinguish the following three expressions.

* `bordisms.ketBordism A B N` is the ket bordism |N⟩_Bord : ∅ ⟶ B ⊔ Ā
  of (3.31). It uses ρ_A and partial duality.
* `bordisms.ket partitionFunction N` is the vector |N⟩. The overlap of |N₁⟩ and |N₂⟩
  is ζ evaluated on the trace pairing (3.29)–(3.32).
* `bordisms.HSHom partitionFunction A B` is the completion of the span of these vectors,
  the morphism space 𝒞_BU^HS(A → B) in §7.1. The unitary
  `bordisms.ketUnitary` identifies it with ℋ_{B ⊔ Ā}.

Here `partitionFunction.ζ` is the partition function on closed bordisms.
`Bordisms.tracePairingData` supplies the operations from the unitary bordism
category. The geometric identity (3.32) is proved in GluingTracePairing.
The trace inequality for finite linear combinations, Proposition B.1,
will allow composition to extend to the completion.
-/

@[expose] public noncomputable section
namespace Wormholes

universe u v w r
variable {Closed : Type u} {Obj : Type v} [Star Closed]

/-- Composition, adjoint, ordinary trace and ket bordisms.
Each equality holds before applying ζ. There is no unit axiom for
the possibly non-unital bordism category. -/
structure TracePairingData (reflection : ReflectionData.{u,v,w} Closed Obj) where
  Hom : Obj → Obj → Type r
  comp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  dag : {A B : Obj} → Hom A B → Hom B A
  assoc : ∀ {A B C E} (f : Hom C E) (g : Hom B C) (h : Hom A B),
    comp (comp f g) h = comp f (comp g h)
  invol : ∀ {A B} (f : Hom A B), dag (dag f) = f
  reverse : ∀ {A B C} (g : Hom B C) (f : Hom A B),
    dag (comp g f) = comp (dag f) (dag g)
  /-- The ordinary trace tr_Bord N of (3.28), with θ inserted. -/
  bordismTrace : {A : Obj} → Hom A A → Closed
  cyclic : ∀ {A B} (f : Hom A B) (g : Hom B A), bordismTrace (comp g f) = bordismTrace (comp f g)
  /-- The outgoing spatial manifold B ⊔ Ā for N : A ⟶ B. -/
  ketBoundary : Obj → Obj → Obj
  ketBordism : ∀ A B, Hom A B ≃ reflection.Filling (ketBoundary A B)
  /-- The trace pairing is the overlap of ket bordisms, (3.32). -/
  pairing : ∀ {A B} (f g : Hom A B),
    reflection.overlap (ketBordism A B f) (ketBordism A B g) = bordismTrace (comp (dag f) g)

namespace TracePairingData
variable {reflection : ReflectionData Closed Obj} (bordisms : TracePairingData reflection) {A B C E : Obj}

/-- The closed manifold tr_Bord(N₁† ∘ N₂) of (3.29). -/
def tracePairing (f g : bordisms.Hom A B) : Closed := bordisms.bordismTrace (bordisms.comp (bordisms.dag f) g)

theorem tracePairing_star (f g : bordisms.Hom A B) : star (bordisms.tracePairing f g) =
    bordisms.tracePairing g f := by
  simp only [tracePairing, ← bordisms.pairing, reflection.overlap_star]

theorem tracePairing_dag (f g : bordisms.Hom A B) : bordisms.tracePairing (bordisms.dag f) (bordisms.dag g) =
    star (bordisms.tracePairing f g) := by
  rw [bordisms.tracePairing_star, tracePairing, bordisms.invol, tracePairing, bordisms.cyclic]

theorem tracePairing_left (g : bordisms.Hom B C) (f : bordisms.Hom A B) (h : bordisms.Hom A C) :
    bordisms.tracePairing (bordisms.comp g f) h = bordisms.tracePairing f (bordisms.comp (bordisms.dag g)
      h) := by
  simp only [tracePairing, bordisms.reverse, bordisms.assoc]

theorem tracePairing_right (f : bordisms.Hom A B) (g : bordisms.Hom B C) (h : bordisms.Hom A C) :
    bordisms.tracePairing (bordisms.comp g f) h = bordisms.tracePairing g (bordisms.comp h (bordisms.dag
      f)) := by
  simp only [tracePairing, bordisms.reverse, bordisms.assoc]
  rw [bordisms.cyclic, bordisms.assoc]

/-- Figure 18. Folding the trace twice gives two preparations on
the same four boundary components. `straight` and `crossed` are the
preparations before and after interchanging the repeated boundary.
The three equations compute their overlaps as closed manifolds.
See `Gluing.traceFolds` for the construction using the adjoint and
the symmetry with the twist. -/
structure TraceFold [CommMonoid Closed] (A B C : Obj) where
  boundary : Obj
  straight : bordisms.Hom B C → bordisms.Hom A B → reflection.Filling boundary
  crossed : bordisms.Hom B C → bordisms.Hom A B → reflection.Filling boundary
  product : ∀ i j k l, reflection.overlap (straight i j) (straight k l) =
    bordisms.tracePairing i k * bordisms.tracePairing l j
  permuted : ∀ i j k l, reflection.overlap (crossed i j) (crossed k l) =
    bordisms.tracePairing i k * bordisms.tracePairing l j
  crossing : ∀ i j k l, reflection.overlap (straight i j) (crossed k l) =
    bordisms.tracePairing (bordisms.comp i l) (bordisms.comp k j)

variable [CommMonoid Closed] [TopologicalSpace Closed] (partitionFunction : PartitionFunction reflection)

/-- The kernel (7.6) on bordisms A ⟶ B, obtained from (4.3)
by the ket bordism bijection. -/
def homKernel (A B : Obj) : PositiveKernel (bordisms.Hom A B) :=
  stateKernel fun f => (partitionFunction.kernel (bordisms.ketBoundary A B)).ket (bordisms.ketBordism A B f)

@[simp] theorem homKernel_value (f g : bordisms.Hom A B) :
    (bordisms.homKernel partitionFunction A B).value f g = partitionFunction.ζ (bordisms.tracePairing f g) := by
  rw [homKernel, stateKernel_value, PositiveKernel.inner_ket, partitionFunction.kernel_value, bordisms.pairing]
  rfl

/-- The Hilbert–Schmidt morphisms 𝒞_BU^HS(A → B) ≃ ℋ_{B ⊔ Ā}.
The null space is quotiented out in taking the completion. -/
abbrev HSHom (A B : Obj) := (bordisms.homKernel partitionFunction A B).Hilbert

/-- An individual bordism, viewed as a vector. -/
abbrev ket (f : bordisms.Hom A B) : bordisms.HSHom partitionFunction A B :=
    (bordisms.homKernel partitionFunction A B).ket f

local notation "∣" N "⟩" => bordisms.ket partitionFunction N

theorem overlap (f g : bordisms.Hom A B) :
    inner ℂ ∣f⟩ ∣g⟩ = partitionFunction.ζ (bordisms.tracePairing f g) := by
  rw [ket, ket, PositiveKernel.inner_ket, bordisms.homKernel_value]

/-- Proposition B.1, (B.1)–(B.2). The finitely supported functions
c,d describe the two morphisms of 𝒞_BU^pre in (7.2)–(7.3). -/
theorem trace_bound (P : bordisms.TraceFold A B C) (c : bordisms.Hom B C →₀ ℂ) (d : bordisms.Hom A B →₀ ℂ) :
    ‖c.sum (fun i a => d.sum fun j b => (a*b) • ∣bordisms.comp i j⟩)‖ ≤
      ‖(bordisms.homKernel partitionFunction B C).embed c‖ * ‖(bordisms.homKernel partitionFunction A B).embed
        d‖ := by
  apply traceInequality (bordisms.homKernel partitionFunction B C) (bordisms.homKernel partitionFunction A B)
    (fun i j => ∣bordisms.comp i j⟩)
    (fun i j => (partitionFunction.kernel P.boundary).ket (P.straight i j))
    (fun i j => (partitionFunction.kernel P.boundary).ket (P.crossed i j))
  · intros
    rw [PositiveKernel.inner_ket, partitionFunction.kernel_value, P.product, map_mul,
      bordisms.homKernel_value, bordisms.homKernel_value]
  · intros
    rw [PositiveKernel.inner_ket, partitionFunction.kernel_value, P.permuted, map_mul,
      bordisms.homKernel_value, bordisms.homKernel_value]
  · intros
    rw [PositiveKernel.inner_ket, partitionFunction.kernel_value, P.crossing, bordisms.overlap]

end TracePairingData
end Wormholes
