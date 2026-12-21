module

public import Wormholes.BoundaryOps

/-!
# Gluing identities for bordisms and their specialization to cylinders

The two contraction identities hold for arbitrary bordisms. For
cylinders the semigroup law (3.22) gives the parameter s + t + 5r
in `CylinderReversals.ContractionIdentities`.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData
universe h h' i
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}


namespace BoundaryOps
variable (boundaryOps : BoundaryOps kets)

/-- Follow c by A ≅ ∅ ⊔ A, then by |f⟩_Bord ⊔ b. -/
def insertLeft (A : Obj) (f b c : bordisms.Hom A A) :
    bordisms.Hom A (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A) :=
  bordisms.comp (disjointUnion.pair (kets.ketBordism A A f) b) (boundaryOps.post (boundaryOps.unitL A) c)

def insertRight (A : Obj) (f : bordisms.Hom A A) (b c : bordisms.Hom (kets.bar A) (kets.bar A)) :
    bordisms.Hom (kets.bar A) (disjointUnion.obj (kets.bar A) (disjointUnion.obj A (kets.bar A))) :=
  bordisms.comp (disjointUnion.pair b (kets.ketBordism A A f)) (boundaryOps.post (boundaryOps.unitR
    (kets.bar A)) c)

/-- Conjugation of bordisms and the gluing identities for their kets.
They are stated before applying a QFT. -/
structure Gluing where
  post_comp : ∀ {A B C E} (u : boundaryOps.Iso C E) (f : bordisms.Hom B C) (g : bordisms.Hom A B),
    bordisms.comp (boundaryOps.post u f) g = boundaryOps.post u (bordisms.comp f g)
  conj : ∀ {A B}, bordisms.Hom A B → bordisms.Hom (kets.bar A) (kets.bar B)
  cylinder : ∀ A t, 0 < t → conj (cylinders.cyl A t) = cylinders.cyl (kets.bar A) t
  slide : ∀ {A B C E} (f : bordisms.Hom A B) (g : bordisms.Hom C E) (b : bordisms.Hom B C),
    bordisms.comp (disjointUnion.pair g (bordisms.dag (conj f))) (kets.ketBordism B C b) =
      kets.ketBordism A E (bordisms.comp (bordisms.comp g b) f)
  exchange : ∀ A (f : bordisms.Hom A A), boundaryOps.post (boundaryOps.exchange A) (kets.ketBordism A A f) =
    kets.ketBordism (kets.bar A) (kets.bar A) (conj (bordisms.dag f))
  contractLeft : ∀ A (f g b c d e : bordisms.Hom A A),
    bordisms.comp (bordisms.dag (boundaryOps.insertLeft A f b c))
      (boundaryOps.post (boundaryOps.exchangeOuterLeft A (kets.bar A)) (boundaryOps.insertLeft A g d e)) =
        bordisms.comp (bordisms.dag (bordisms.comp b c)) (bordisms.comp (bordisms.comp g (bordisms.dag f))
          (bordisms.comp d e))
  contractRight : ∀ A (f g : bordisms.Hom A A) (b c d e : bordisms.Hom (kets.bar A) (kets.bar A)),
    bordisms.comp (bordisms.dag (boundaryOps.insertRight A f b c))
      (boundaryOps.post (boundaryOps.exchangeOuterRight A (kets.bar A)) (boundaryOps.insertRight A g d e)) =
        bordisms.comp (bordisms.dag (bordisms.comp b c)) (bordisms.comp (conj (bordisms.comp (bordisms.dag
          g) f)) (bordisms.comp d e))

def reversals : kets.CylinderReversals where
  unL A t := boundaryOps.post (boundaryOps.unitL A) (cylinders.cyl A t)
  unR A t := boundaryOps.post (boundaryOps.unitR A) (cylinders.cyl A t)
  exchangeCylindersLeft A t := boundaryOps.post (boundaryOps.exchangeOuterLeft A (kets.bar A))
    (disjointUnion.pair (disjointUnion.pair (cylinders.cyl A t)
    (cylinders.cyl (kets.bar A) t)) (cylinders.cyl A t))
  exchangeCylindersRight A t := boundaryOps.post (boundaryOps.exchangeOuterRight A (kets.bar A))
    (disjointUnion.pair (cylinders.cyl (kets.bar A) t)
    (disjointUnion.pair (cylinders.cyl A t) (cylinders.cyl (kets.bar A) t)))

variable {boundaryOps} (gluingData : boundaryOps.Gluing)

def Gluing.conjugate : kets.ConjugateData where
  conj := gluingData.conj
  slide := by
    intro A B f t ht
    rw [gluingData.slide, cylinders.add B t t ht ht]

def Gluing.doubleData : kets.DoubleData where
  double A t := boundaryOps.post (boundaryOps.double A) (cylinders.cyl A t)
  exchange A t := boundaryOps.post (boundaryOps.exchange A) (disjointUnion.pair (cylinders.cyl A t)
    (cylinders.cyl (kets.bar A) t))
  add := by
    intro A r t hr ht
    rw [cylinders.add A r t hr ht, gluingData.post_comp]
  exchange_cylinderKet := by
    intro A r hr
    rw [gluingData.post_comp, kets.slide _ _ _ hr hr, ← cylinders.add _ _ _ hr (add_pos hr hr),
      gluingData.exchange, cylinders.self _ _ (by positivity), gluingData.cylinder _ _ (by positivity)]

include gluingData in
theorem Gluing.cylinderContractions : boundaryOps.reversals.ContractionIdentities := by
  constructor
  · intro A r s t hr hs ht
    let q := r / 2
    have hq : 0 < q := half_pos hr
    have h₁ : bordisms.comp (boundaryOps.reversals.exchangeCylindersLeft A r)
      (boundaryOps.reversals.insert A t r) =
        boundaryOps.post (boundaryOps.exchangeOuterLeft A (kets.bar A)) (boundaryOps.insertLeft A
          (cylinders.cyl A (r + (t + r))) (cylinders.cyl A (r + q)) (cylinders.cyl A q)) := by
      unfold KetBordisms.CylinderReversals.insert reversals insertLeft
      dsimp only
      rw [gluingData.post_comp, ← bordisms.assoc, ← disjointUnion.interchange, kets.slide _ _ _ ht hr,
        ← cylinders.add A r _ hr (add_pos ht hr), ← cylinders.add A r _ hr hq]
    rw [h₁]
    change bordisms.comp (bordisms.dag (boundaryOps.insertLeft A (cylinders.cyl A s) (cylinders.cyl A q)
      (cylinders.cyl A q))) _ = _
    rw [gluingData.contractLeft, ← cylinders.add A q q hq hq, ← cylinders.add A _ q (add_pos hr hq) hq,
      cylinders.self _ _ (add_pos hq hq), cylinders.self _ _ hs, ← cylinders.add A _ _ (by positivity) hs,
      ← cylinders.add A _ _ (by positivity) (by positivity), ← cylinders.add A _ _ (by positivity)
        (by positivity)]
    congr 1
    unfold q
    ring
  · intro A r s t hr hs ht
    let q := r / 2
    have hq : 0 < q := half_pos hr
    have h₁ : bordisms.comp (boundaryOps.reversals.exchangeCylindersRight A r)
      (boundaryOps.reversals.insertR A t r) =
        boundaryOps.post (boundaryOps.exchangeOuterRight A (kets.bar A)) (boundaryOps.insertRight A
          (cylinders.cyl A (r + (t + r))) (cylinders.cyl (kets.bar A) (r + q))
            (cylinders.cyl (kets.bar A) q)) := by
      unfold KetBordisms.CylinderReversals.insertR reversals insertRight
      dsimp only
      rw [gluingData.post_comp, ← bordisms.assoc, ← disjointUnion.interchange, kets.slide _ _ _ ht hr,
        ← cylinders.add A r _ hr (add_pos ht hr), ← cylinders.add _ r _ hr hq]
    rw [h₁]
    change bordisms.comp (bordisms.dag (boundaryOps.insertRight A (cylinders.cyl A s) (cylinders.cyl _ q)
      (cylinders.cyl _ q))) _ = _
    rw [gluingData.contractRight, ← cylinders.add _ q q hq hq, ← cylinders.add _ _ q (add_pos hr hq) hq,
      cylinders.self _ _ (add_pos hq hq), cylinders.self A _ (by positivity), ← cylinders.add A _ _ (by positivity) hs,
      gluingData.cylinder _ _ (by positivity), ← cylinders.add _ _ _ (by positivity) (by positivity),
      ← cylinders.add _ _ _ (by positivity) (by positivity)]
    congr 1
    unfold q
    ring

/-- Combine the gluing identities with the trace pairing and partial
composition to obtain the identities used in the construction of
the QFT. This step is independent of ζ. -/
def Gluing.analyticData (fold : bordisms.TraceFolds) (partialComposition : disjointUnion.PartialComposition)
    (glue : partialComposition.Gluing) :
    AnalyticData kets where
  collars :=
    { reversals := boundaryOps.reversals
      cylinderContractions := gluingData.cylinderContractions
      assoc := fun A B C t => boundaryOps.post (boundaryOps.assoc A B C)
        (disjointUnion.pair (disjointUnion.pair (cylinders.cyl A t) (cylinders.cyl B t)) (cylinders.cyl C t))
      swap := fun A B t => boundaryOps.post (boundaryOps.swap A B) (disjointUnion.pair (cylinders.cyl A t)
        (cylinders.cyl B t)) }
  conjugate := gluingData.conjugate
  twice := gluingData.doubleData
  traceFolds := fold
  partialComposition := partialComposition
  gluing := glue

theorem Gluing.isomorphismsOnCylinders (fold : bordisms.TraceFolds) (partialComposition :
    disjointUnion.PartialComposition) (glue : partialComposition.Gluing) :
    boundaryOps.IsomorphismsOnCylinders (gluingData.analyticData fold partialComposition glue) := by
  constructor <;> intros <;> rfl

end BoundaryOps
end Wormholes.TracePairingData
