module

public import Wormholes.BordismOperations
public import Wormholes.GeometricAmplitude

/-!
# Positive cylinders (3.22), conjugation and the ordinary thermal trace

The categorical proof uses a semigroup of self-adjoint cylinders,
compatibility with disjoint union and conjugation, and the ability
to cut off a sufficiently short cylinder at the outgoing boundary.
See SourcePositiveTime and SourceCylinders for their construction.

`Thermal` concerns the class of the ordinary trace, before applying
ζ. SourceThermal proves it from continuous descent and the chosen
continuous time translations. `Conjugation.natural` is the
naturality of ket bordisms under composition, as in (A.37).
-/

@[expose] public noncomputable section

namespace Wormholes

universe u v r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]

namespace Bordisms
variable (bordisms : Bordisms.{u,v,r} Closed Obj)

/-- The cylinders C_B(β) for β > 0. We need no identity bordism at B. -/
structure Cylinders where
  /-- An arrow only at strictly positive time. -/
  atTime : ∀ A (s : ℝ), 0 < s → bordisms.Hom A A
  append : ∀ A s t (hs : 0 < s) (ht : 0 < t),
    atTime A (s+t) (add_pos hs ht) = bordisms.comp (atTime A s hs) (atTime A t ht)
  reflect : ∀ A s hs, bordisms.dag (atTime A s hs) = atTime A s hs
  /-- Run both components for the same time. -/
  union : ∀ A C s hs, atTime (bordisms.disj A C) s hs =
    bordisms.pair (atTime A s hs) (atTime C s hs)
  /-- An outgoing cylinder C_B(β) with β > 0 allowed to depend on the bordism. -/
  cut : ∀ {A C} (f : bordisms.Hom A C), ∃ (s : ℝ) (hs : 0 < s),
    ∃ g : bordisms.Hom A C, bordisms.comp (atTime C s hs) g = f

variable {bordisms} (cylinders : bordisms.Cylinders)

/-- The arbitrary extension below is used to apply right-hand limits.
Every geometric assertion about it is made at positive times. -/
def Cylinders.cyl (A : Obj) (s : ℝ) :=
  if hs : 0 < s then cylinders.atTime A s hs else cylinders.atTime A 1 one_pos

theorem Cylinders.cyl_pos (A : Obj) (s : ℝ) (hs : 0 < s) :
    cylinders.cyl A s = cylinders.atTime A s hs := by simp only [cyl, hs, ↓reduceDIte]

/-- A single positive cut gives the "for sufficiently small β" statement
in the proof of the approximate identity (Proposition B.9). The bound may
depend on the bordism, including its boundary identification. -/
theorem Cylinders.cut_small {A C : Obj} (f : bordisms.Hom A C) :
    ∃ δ > (0 : ℝ), ∀ t (ht : 0 < t), t < δ →
      ∃ g : bordisms.Hom A C, bordisms.comp (cylinders.atTime C t ht) g = f := by
  obtain ⟨δ, hδ, g, rfl⟩ := cylinders.cut f
  refine ⟨δ, hδ, fun t ht h => ⟨bordisms.comp (cylinders.atTime C (δ - t) (sub_pos.mpr h)) g, ?_⟩⟩
  rw [← bordisms.assoc, ← cylinders.append, ← cylinders.cyl_pos, show t + (δ - t) = δ by abel, cylinders.cyl_pos _ _ hδ]

/-- Conjugation on bordisms commutes with time translation.
The equation for ket bordisms composes at both boundaries. -/
structure Conjugation {bordisms : Bordisms.{u,v,r} Closed Obj} (cylinders : bordisms.Cylinders) where
  conj : ∀ {A C}, bordisms.Hom A C → bordisms.Hom (bordisms.bar A) (bordisms.bar C)
  cylinder : ∀ A s hs, conj (cylinders.atTime A s hs) = cylinders.atTime (bordisms.bar A) s hs
  natural : ∀ {A C E F} (f : bordisms.Hom A C) (g : bordisms.Hom E F) (b : bordisms.Hom C E),
    bordisms.comp (bordisms.pair g (bordisms.dag (conj f))) (bordisms.ketBordism C E b) =
      bordisms.ketBordism A F (bordisms.comp (bordisms.comp g b) f)

namespace Cylinders

section Topology
variable [TopologicalSpace Closed]

/-- β ↦ tr_Bord C_B(β) is continuous on (0,∞). -/
def Thermal : Prop :=
  ∀ A, ContinuousOn (fun t => bordisms.bordismTrace (cylinders.cyl A t)) (Set.Ioi (0 : ℝ))

def collars (ht : cylinders.Thermal) : bordisms.tracePairingData.CylinderSemigroup where
  cyl := cylinders.cyl
  add A s t hs ht := by
    change cylinders.cyl A (s+t) = bordisms.comp (cylinders.cyl A s) (cylinders.cyl A t)
    rw [cyl_pos _ _ _ hs, cyl_pos _ _ _ ht, cyl_pos _ _ _ (add_pos hs ht), cylinders.append]
  self A s hs := by
    change bordisms.dag (cylinders.cyl A s) = _
    rw [cyl_pos _ _ _ hs, cylinders.reflect]
  thermal := ht
  cut := by
    intro A C f
    obtain ⟨s,hs,g,hg⟩ := cylinders.cut f
    exact ⟨s,hs,g,by rw [cylinders.cyl_pos C s hs]; exact hg⟩

theorem collars_pair (ht : cylinders.Thermal) (A C : Obj) (s : ℝ) (hs : 0 < s) :
    (cylinders.collars ht).cyl (bordisms.tensor.obj A C) s =
      bordisms.tensor.pair ((cylinders.collars ht).cyl A s) ((cylinders.collars ht).cyl C s) := by
  change cylinders.cyl (bordisms.disj A C) s = bordisms.pair (cylinders.cyl A s) (cylinders.cyl C s)
  simp only [cylinders.cyl_pos _ _ hs, cylinders.union]

/-- The collar slide is a consequence of ordinary covariance. -/
def ketBordisms (ht : cylinders.Thermal) (conjugation : Conjugation cylinders) :
    TracePairingData.KetBordisms bordisms.spatial bordisms.tensor (cylinders.collars ht) where
  bar := bordisms.bar
  ketBordism := bordisms.ketBordism
  tracePairing_ketBordism := by
    intro A C f g
    change bordisms.bordismTrace (bordisms.comp (bordisms.dag (bordisms.ketBordism A C f))
      (bordisms.ketBordism A C g)) = _
    exact (bordisms.bordismTrace_empty _).trans (bordisms.ketBordism_pairing f g)
  slide := by
    intro A C f s t hs ht
    change bordisms.comp (bordisms.pair f (cylinders.cyl (bordisms.bar A) t)) (bordisms.ketBordism A A
      (cylinders.cyl A s)) =
      bordisms.ketBordism A C (bordisms.comp f (cylinders.cyl A (s+t)))
    have h := conjugation.natural (cylinders.atTime A t ht) f (cylinders.atTime A s hs)
    erw [conjugation.cylinder, cylinders.reflect, bordisms.assoc, ← cylinders.append] at h
    rw [cylinders.cyl_pos _ _ ht, cylinders.cyl_pos _ _ hs, cylinders.cyl_pos _ _ (add_pos hs ht)]
    exact h

end Topology

open GeometricAmplitude

/-- An auxiliary criterion for `Thermal`. For each A suppose that
tr_Bord C_A(β) has representatives on a fixed manifold, with 𝓧-structure
varying continuously for β > 0. The classes then vary continuously. -/
theorem thermal_of_representatives {M : Type*} {X : M → Type*} [∀ m, TopologicalSpace (X m)]
    (classOf : ∀ m, X m → Closed) (manifold : Obj → M)
    (xStructure : ∀ A, ℝ → X (manifold A))
    (hs : ∀ A, ContinuousOn (xStructure A) (Set.Ioi (0 : ℝ)))
    (hc : ∀ A t (ht : 0 < t), classOf (manifold A) (xStructure A t) = bordisms.bordismTrace
      (cylinders.atTime A t ht)) :
    letI := finalTopology classOf
    cylinders.Thermal :=
  continuous_thermalClasses_of_representatives classOf (fun A t => bordisms.bordismTrace (cylinders.cyl A
    t)) manifold xStructure hs
    (fun A t ht => by rw [cylinders.cyl_pos _ _ ht, hc _ _ ht])

end Cylinders

end Bordisms
end Wormholes
