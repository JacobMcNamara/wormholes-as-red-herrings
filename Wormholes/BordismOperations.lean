module

public import Wormholes.CylinderStates

/-!
# Operations in the 𝓧-bordism category (§§3.1–3.2)

`Bordisms` records the operations used in the analytic proof.
In the application `Hom A B` is the set of 𝓧-bordisms A ⟶ B up to
𝓧-isomorphism relative to the boundary germs. `dag` is the adjoint
(3.17), `pair` is disjoint union, and `bar` denotes conjugation.
Only the identity of ∅ is needed. Spatial isomorphisms act by
changing boundary identifications (§3.1).

The assignments `reflection`, `tracePairingData`, `spatial` and `tensor` use
these same bordisms for (4.2), the trace pairing, preparations from
∅ and disjoint union, respectively.
-/

@[expose] public noncomputable section

namespace Wormholes

universe u v r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]

/-- The geometric operations and identities, before evaluating ζ.
`Spatial.Germ.Outward.BordismGluing.bordisms` constructs them from gluing. -/
structure Bordisms (Closed : Type u) [Star Closed] [CommMonoid Closed] (Obj : Type v) where
  Hom : Obj → Obj → Type r
  empty : Obj
  disj : Obj → Obj → Obj
  bar : Obj → Obj
  comp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  dag : {A B : Obj} → Hom A B → Hom B A
  pair : {A B C E : Obj} → Hom A B → Hom C E → Hom (disj A C) (disj B E)
  /-- N ↦ |N⟩_Bord as in (3.31). -/
  ketBordism : ∀ A B, Hom A B ≃ Hom empty (disj B (bar A))
  closed : Hom empty empty ≃ Closed
  /-- The ordinary trace (3.28) is the super-trace of θ_B ∘ N. -/
  bordismTrace : {A : Obj} → Hom A A → Closed
  assoc : ∀ {A B C E} (f : Hom C E) (g : Hom B C) (h : Hom A B),
    comp (comp f g) h = comp f (comp g h)
  invol : ∀ {A B} (f : Hom A B), dag (dag f) = f
  reverse : ∀ {A B C} (g : Hom B C) (f : Hom A B),
    dag (comp g f) = comp (dag f) (dag g)
  closed_comp : ∀ f g, closed (comp f g) = closed f * closed g
  closed_dag : ∀ f, closed (dag f) = star (closed f)
  unit_in : ∀ {A} (f : Hom A empty), comp (closed.symm 1) f = f
  interchange : ∀ {A B C E F secondTarget} (g : Hom B C) (f : Hom A B) (j : Hom F secondTarget) (i : Hom E F),
    pair (comp g f) (comp j i) = comp (pair g j) (pair f i)
  dag_pair : ∀ {A B C E} (f : Hom A B) (g : Hom C E), dag (pair f g) = pair (dag f) (dag g)
  bordismTrace_empty : ∀ f : Hom empty empty, bordismTrace f = closed f
  bordismTrace_pair : ∀ {A B} (f : Hom A A) (g : Hom B B), bordismTrace (pair f g) =
    bordismTrace f * bordismTrace g
  cyclic : ∀ {A B} (f : Hom A B) (g : Hom B A), bordismTrace (comp g f) = bordismTrace (comp f g)
  /-- Equation (3.32), or equivalently (A.16). -/
  ketBordism_pairing : ∀ {A B} (f g : Hom A B),
    closed (comp (dag (ketBordism A B f)) (ketBordism A B g)) = bordismTrace (comp (dag f) g)

namespace Bordisms

variable (bordisms : Bordisms.{u,v,r} Closed Obj)

theorem dag_empty : bordisms.dag (bordisms.closed.symm 1) = bordisms.closed.symm 1 := by
  let e := bordisms.closed.symm 1
  have h := bordisms.unit_in (bordisms.dag e)
  have h' := congrArg bordisms.dag (bordisms.unit_in (bordisms.dag e))
  rw [bordisms.reverse, bordisms.invol] at h'
  exact h.symm.trans h'

theorem unit_out {A : Obj} (g : bordisms.Hom bordisms.empty A) : bordisms.comp g (bordisms.closed.symm 1) =
    g := by
  have h := congrArg bordisms.dag (bordisms.unit_in (bordisms.dag g))
  rwa [bordisms.reverse, bordisms.invol, bordisms.dag_empty] at h

/-- Preparations are exactly the morphisms out of the empty boundary. -/
def reflection : ReflectionData Closed Obj where
  Filling A := bordisms.Hom bordisms.empty A
  overlap f g := bordisms.closed (bordisms.comp (bordisms.dag f) g)
  overlap_star := by
    intro A f g
    rw [← bordisms.closed_dag, bordisms.reverse, bordisms.invol]

def tracePairingData : TracePairingData bordisms.reflection where
  Hom := bordisms.Hom
  comp := bordisms.comp
  dag := bordisms.dag
  assoc := bordisms.assoc
  invol := bordisms.invol
  reverse := bordisms.reverse
  bordismTrace := bordisms.bordismTrace
  cyclic := bordisms.cyclic
  ketBoundary A C := bordisms.disj C (bordisms.bar A)
  ketBordism := bordisms.ketBordism
  pairing := bordisms.ketBordism_pairing

def spatial : bordisms.tracePairingData.SpatialData where
  empty := bordisms.empty
  prepare _ := Equiv.refl _
  pairing f g := (bordisms.bordismTrace_empty (bordisms.comp (bordisms.dag f) g)).symm
  closed := bordisms.closed
  closed_comp := bordisms.closed_comp
  closed_gram := by
    intro f g
    change bordisms.bordismTrace (bordisms.comp (bordisms.dag f) g) = _
    erw [bordisms.bordismTrace_empty, bordisms.closed_comp, bordisms.closed_dag]
    rfl
  unit_in := bordisms.unit_in
  unit_out := bordisms.unit_out

def tensor : bordisms.tracePairingData.TensorData where
  obj := bordisms.disj
  pair := bordisms.pair
  tracePairing_pair := by
    intro A C E F f f' g g'
    change bordisms.bordismTrace (bordisms.comp (bordisms.dag (bordisms.pair f g)) (bordisms.pair f' g')) =
      bordisms.bordismTrace (bordisms.comp (bordisms.dag f) f') * bordisms.bordismTrace (bordisms.comp
        (bordisms.dag g) g')
    erw [bordisms.dag_pair, ← bordisms.interchange, bordisms.bordismTrace_pair]
  interchange := bordisms.interchange
  dagger := bordisms.dag_pair

end Bordisms
end Wormholes
