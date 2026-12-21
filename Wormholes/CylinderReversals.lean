module

public import Wormholes.CylinderContraction
public import Wormholes.TensorRepresentation

/-!
# Gluing the kets of two cylinders (§3.2 and Appendix A)

Insert |C_A(t)⟩_Bord next to a copy of A or Ā. Exchange the two copies
of A or the two copies of Ā, including the twist from the ket identity.
Glue to the adjoint of the insertion with parameter s. For r, s, t > 0
the two gluing identities give C_A(s+t+5r) and C_{Ā}(s+t+5r).

The unit identities describe the action of the unit isomorphisms
after adjoining cylinders with parameter r. The final equalities are
the corresponding matrix coefficients in a QFT. Equation (4.8) will
let us take r ↓ 0.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.KetBordisms

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
    bordisms.CylinderSemigroup} {partitionFunction : PartitionFunction reflection}

/-- The two unit isomorphisms and the maps that exchange the outer
components and apply θ_{Ā} to the Ā in the pair A ⊔ Ā, each composed
with a positive cylinder. -/
structure CylinderReversals (kets : KetBordisms spatial disjointUnion cylinders) where
  unL : ∀ A, ℝ → bordisms.Hom A (disjointUnion.obj spatial.empty A)
  unR : ∀ A, ℝ → bordisms.Hom A (disjointUnion.obj A spatial.empty)
  exchangeCylindersLeft : ∀ A, ℝ → bordisms.Hom (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A)
    (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A)
  exchangeCylindersRight : ∀ A, ℝ → bordisms.Hom (disjointUnion.obj (kets.bar A)
    (disjointUnion.obj A (kets.bar A)))
    (disjointUnion.obj (kets.bar A) (disjointUnion.obj A (kets.bar A)))

namespace CylinderReversals

variable {kets : KetBordisms spatial disjointUnion cylinders} (D : CylinderReversals kets)

/-- Insert |C_A(s)⟩_Bord to the left of A. Split the auxiliary
cylinder C_A(r) into two copies of C_A(r/2). -/
def insert (A : Obj) (s r : ℝ) : bordisms.Hom A (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A) :=
  bordisms.comp (disjointUnion.pair (kets.ketBordism A A (cylinders.cyl A s)) (cylinders.cyl A (r / 2)))
    (D.unL A (r / 2))

/-- Insert |C_A(s)⟩_Bord to the right of Ā. -/
def insertR (A : Obj) (s r : ℝ) :
    bordisms.Hom (kets.bar A) (disjointUnion.obj (kets.bar A) (disjointUnion.obj A (kets.bar A))) :=
  bordisms.comp (disjointUnion.pair (cylinders.cyl (kets.bar A) (r / 2))
    (kets.ketBordism A A (cylinders.cyl A s)))
    (D.unR (kets.bar A) (r / 2))

/-- Gluing after exchanging the two copies of A or of Ā. -/
structure ContractionIdentities : Prop where
  contractLeft : ∀ A (r s t : ℝ), 0 < r → 0 < s → 0 < t →
    bordisms.comp (bordisms.dag (D.insert A s r)) (bordisms.comp (D.exchangeCylindersLeft A r)
      (D.insert A t r)) =
      cylinders.cyl A ((s + t) + (r + r + r + r + r))
  contractRight : ∀ A (r s t : ℝ), 0 < r → 0 < s → 0 < t →
    bordisms.comp (bordisms.dag (D.insertR A s r)) (bordisms.comp (D.exchangeCylindersRight A r)
      (D.insertR A t r)) =
      cylinders.cyl (kets.bar A) ((s + t) + (r + r + r + r + r))

variable (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders)
  (V : EuclideanEvolution.Factorization evolution disjointUnion)

/-- The vector adjoined at ∅ is 1 ∈ ℂ under (4.9). -/
structure UnitLaw : Prop where
  left : ∀ A (r : ℝ), 0 < r → ∀ x : evolution.stateSpace A,
    evolution.op (D.unL A r) x = V.pure spatial.empty A evolution.one (evolution.op (cylinders.cyl A r) x)
  right : ∀ A (r : ℝ), 0 < r → ∀ x : evolution.stateSpace A,
    evolution.op (D.unR A r) x = V.pure A spatial.empty (evolution.op (cylinders.cyl A r) x) evolution.one

private theorem op_half_half (A : Obj) (r : ℝ) (hr : 0 < r) (x : evolution.stateSpace A) :
    evolution.op (cylinders.cyl A (r / 2)) (evolution.op (cylinders.cyl A (r / 2)) x) =
      evolution.op (cylinders.cyl A r) x := by
  rw [← ContinuousLinearMap.comp_apply, ← evolution.comp,
    ← cylinders.add A _ _ (half_pos hr) (half_pos hr), add_halves]

theorem op_insert (hUnit : D.UnitLaw evolution V) (A : Obj) (s r : ℝ) (hr : 0 < r) (x : evolution.stateSpace A) :
    evolution.op (D.insert A s r) x =
      V.pure (disjointUnion.obj A (kets.bar A)) A (kets.cylinderState evolution A s)
        (evolution.op (cylinders.cyl A r) x) := by
  rw [insert, evolution.comp, ContinuousLinearMap.comp_apply, hUnit.left A _ (half_pos hr),
    V.naturality, op_half_half evolution A r hr]
  rfl

theorem op_insertR (hUnit : D.UnitLaw evolution V) (A : Obj) (s r : ℝ) (hr : 0 < r)
    (x : evolution.stateSpace (kets.bar A)) :
    evolution.op (D.insertR A s r) x =
      V.pure (kets.bar A) (disjointUnion.obj A (kets.bar A)) (evolution.op (cylinders.cyl (kets.bar A) r) x)
        (kets.cylinderState evolution A s) := by
  rw [insertR, evolution.comp, ContinuousLinearMap.comp_apply, hUnit.right _ _ (half_pos hr),
    V.naturality, op_half_half evolution _ r hr]
  rfl

/-- The matrix coefficient on ℋ̃_A is that of Ĉ_A(s+t+5r). -/
theorem inner_insertLeft (hContractions : D.ContractionIdentities) (hUnit : D.UnitLaw evolution V) (A : Obj)
    (r s t : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (x y : evolution.stateSpace A) :
    inner ℂ (V.pure _ _ (kets.cylinderState evolution A s) (evolution.op (cylinders.cyl A r) x))
      (evolution.op (D.exchangeCylindersLeft A r) (V.pure _ _ (kets.cylinderState evolution A t)
        (evolution.op (cylinders.cyl A r) y))) =
    inner ℂ x (evolution.op (cylinders.cyl A ((s + t) + (r + r + r + r + r))) y) := by
  rw [← hContractions.contractLeft A r s t hr hs ht, evolution.comp, evolution.comp, evolution.adjoint,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, D.op_insert evolution V hUnit A s r hr,
    D.op_insert evolution V hUnit A t r hr]

/-- The matrix coefficient on ℋ̃_Ā is that of Ĉ_Ā(s+t+5r). -/
theorem inner_insertRight (hContractions : D.ContractionIdentities) (hUnit : D.UnitLaw evolution V) (A : Obj)
    (r s t : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (x y : evolution.stateSpace (kets.bar A)) :
    inner ℂ (V.pure _ _ (evolution.op (cylinders.cyl (kets.bar A) r) x) (kets.cylinderState evolution A s))
      (evolution.op (D.exchangeCylindersRight A r) (V.pure _ _ (evolution.op (cylinders.cyl (kets.bar A) r) y)
        (kets.cylinderState evolution A t))) =
    inner ℂ x (evolution.op (cylinders.cyl (kets.bar A) ((s + t) + (r + r + r + r + r))) y) := by
  rw [← hContractions.contractRight A r s t hr hs ht, evolution.comp, evolution.comp, evolution.adjoint,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, D.op_insertR evolution V hUnit A s r hr,
    D.op_insertR evolution V hUnit A t r hr]

end CylinderReversals
end Wormholes.TracePairingData.KetBordisms
