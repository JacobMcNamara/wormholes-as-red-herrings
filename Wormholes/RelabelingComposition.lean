module

public import Wormholes.CollaredRelabeling
public import Wormholes.GradedFactorization

/-!
# Composition and tensor products of boundary isomorphisms

Identities on cylinders with positive parameters imply the corresponding
identities for the induced unitaries. The proof for composition uses
two successive strong limits.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.CollaredRelabeling

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup} {disjointUnion : bordisms.TensorData}
  {A B C E : Obj}
  (I : CollaredRelabeling cylinders A B) (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders)

/-- A commuting square between collared arrows and fixed bordisms
still commutes after removing the collars. -/
theorem unitary_intertwine (J : CollaredRelabeling cylinders C E)
    (f : bordisms.Hom A C) (g : bordisms.Hom B E)
    (hfg : ∀ t, 0 < t → bordisms.comp (J.arrow t) f = bordisms.comp g (I.arrow t))
    (x : evolution.stateSpace A) :
    J.unitary evolution (evolution.op f x) = evolution.op g (I.unitary evolution x) := by
  apply tendsto_nhds_unique (J.tendsto_arrow evolution (evolution.op f x))
  apply ((evolution.op g).continuous.continuousAt.tendsto.comp (I.tendsto_arrow evolution x)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change evolution.op g (evolution.op (I.arrow t) x) = evolution.op (J.arrow t) (evolution.op f x)
  rw [← ContinuousLinearMap.comp_apply, ← evolution.comp, ← hfg t ht, evolution.comp,
    ContinuousLinearMap.comp_apply]

/-- Composing compatible relabelings gives the composite unitary. -/
theorem unitary_comp (J : CollaredRelabeling cylinders B C) (K : CollaredRelabeling cylinders A C)
    (hcomp : ∀ s t, 0 < s → 0 < t →
      bordisms.comp (J.arrow s) (I.arrow t) = K.arrow (s + t)) (x : evolution.stateSpace A) :
    K.unitary evolution x = J.unitary evolution (I.unitary evolution x) := by
  apply tendsto_nhds_unique (K.tendsto_arrow evolution x)
  apply (J.tendsto_arrow evolution (I.unitary evolution x)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply tendsto_nhds_unique
    ((evolution.op (J.arrow s)).continuous.continuousAt.tendsto.comp (I.tendsto_arrow evolution x))
  apply ((evolution.op (K.arrow s)).continuous.continuousAt.tendsto.comp (evolution.nondegenerate A x)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change evolution.op (K.arrow s) (evolution.op (cylinders.cyl A t) x) = evolution.op (J.arrow s)
    (evolution.op (I.arrow t) x)
  rw [← ContinuousLinearMap.comp_apply, ← evolution.comp, ← K.add s t hs ht,
    ← hcomp s t hs ht, evolution.comp, ContinuousLinearMap.comp_apply]

/-- Dagger-related positive representatives induce mutually inverse unitaries. -/
theorem unitary_inverse (J : CollaredRelabeling cylinders B A)
    (hdag : ∀ t, 0 < t → J.arrow t = bordisms.dag (I.arrow t)) :
    J.unitary evolution = (I.unitary evolution).symm := by
  ext y
  obtain ⟨x, rfl⟩ := (I.unitary evolution).surjective y
  have h := I.unitary_comp evolution J (identity cylinders A)
    (fun s t hs ht => by rw [hdag s hs, I.source s t hs ht]; rfl) x
  rw [← h, identity_unitary, LinearIsometryEquiv.symm_apply_apply]
  rfl

omit [CommMonoid Closed] in
/-- The target cylinder can also extend the collar. -/
theorem add_target (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    I.arrow (s + t) = bordisms.comp (cylinders.cyl B s) (I.arrow t) := by
  have hh : 0 < s / 2 := half_pos hs
  have e : cylinders.cyl B s = bordisms.comp (I.arrow (s / 2)) (bordisms.dag (I.arrow (s / 2))) := by
    rw [I.target _ _ hh hh, add_halves]
  rw [e, bordisms.assoc, I.source _ _ hh ht, ← I.add _ _ hh (add_pos hh ht),
    ← add_assoc, add_halves]

/-- Relabeling commutes with the cylinder semigroups of the two objects. -/
theorem unitary_cylinder (t : ℝ) (ht : 0 < t) (x : evolution.stateSpace A) :
    I.unitary evolution (evolution.op (cylinders.cyl A t) x) = evolution.op (cylinders.cyl B t)
      (I.unitary evolution x) := by
  apply I.unitary_intertwine evolution I
  intro s hs
  rw [← I.add s t hs ht, ← I.add_target t s ht hs, add_comm]

/-- Dagger itself supplies an inverse family of positive representatives. -/
def dagger : CollaredRelabeling cylinders B A where
  arrow t := bordisms.dag (I.arrow t)
  source s t hs ht := by rw [bordisms.invol, I.target s t hs ht]
  target s t hs ht := by rw [bordisms.invol, I.source s t hs ht]
  add s t hs ht := by rw [add_comm s t, I.add_target t s ht hs, bordisms.reverse, cylinders.self B t ht]

@[simp]
theorem dagger_unitary : I.dagger.unitary evolution = (I.unitary evolution).symm :=
  I.unitary_inverse evolution I.dagger (fun _ _ => rfl)

/-- Parallel geometric relabelings act componentwise on pure states. -/
theorem unitary_pair (L : CollaredRelabeling cylinders C E)
    (K : CollaredRelabeling cylinders (disjointUnion.obj A C) (disjointUnion.obj B E))
      (V : evolution.Factorization disjointUnion)
    (hpair : ∀ t, 0 < t → disjointUnion.pair (I.arrow t) (L.arrow t) = K.arrow t)
    (x : evolution.stateSpace A) (y : evolution.stateSpace C) :
    K.unitary evolution (V.pure A C x y) = V.pure B E (I.unitary evolution x) (L.unitary evolution y) := by
  apply tendsto_nhds_unique (K.tendsto_arrow evolution (V.pure A C x y))
  apply ((V.pure B E).continuous₂.continuousAt.tendsto.comp
    ((I.tendsto_arrow evolution x).prodMk_nhds (L.tendsto_arrow evolution y))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← hpair t ht, V.naturality]
  rfl

/-- Relabeling unitaries preserve the grading. -/
theorem even_unitary (V : evolution.GradedFactorization disjointUnion) (x : evolution.stateSpace A) :
    (V.grade B).parity (I.unitary evolution x) = I.unitary evolution ((V.grade A).parity x) := by
  apply tendsto_nhds_unique
    ((V.grade B).parity.continuous.continuousAt.tendsto.comp (I.tendsto_arrow evolution x))
  apply (I.tendsto_arrow evolution ((V.grade A).parity x)).congr'
  exact Eventually.of_forall fun t => (V.even_op (I.arrow t) x).symm

theorem homogeneous_unitary_iff (V : evolution.GradedFactorization disjointUnion) (p : Bool)
    (x : evolution.stateSpace A) :
    (V.grade B).Homogeneous p (I.unitary evolution x) ↔ (V.grade A).Homogeneous p x := by
  cases p <;> simp [I.even_unitary evolution V, ← map_neg]

end Wormholes.TracePairingData.CollaredRelabeling
