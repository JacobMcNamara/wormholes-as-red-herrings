module

public import Wormholes.GradedFactorization

/-!
# Extensionality on even pure tensors

Bounded linear maps agree on the whole even sector if they agree on pure
tensors of two homogeneous factors of equal parity. Mixed-parity pure tensors
are annihilated by the even projection, so ordinary pure-tensor density gives
the conclusion without a separate density assumption on the even sector.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.EuclideanEvolution.GradedFactorization

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders} {disjointUnion : bordisms.TensorData}
  (V : GradedFactorization evolution disjointUnion)

/-- Pure tensors have the sum of their factors' parities. -/
theorem homogeneous_pure {A B : Obj} {p q : Bool} {a : evolution.stateSpace A} {b : evolution.stateSpace B}
    (ha : (V.grade A).Homogeneous p a) (hb : (V.grade B).Homogeneous q b) :
    (V.grade (disjointUnion.obj A B)).Homogeneous (Bool.xor p q) (V.pure A B a b) := by
  cases p <;> cases q <;>
    simp_all [Grading.Homogeneous, V.even_pure, map_neg, neg_apply]

/-- The even projection fixes equal-parity pure tensors and kills all others. -/
theorem even_component_pure {A B : Obj} {p q : Bool} {a : evolution.stateSpace A} {b : evolution.stateSpace B}
    (ha : (V.grade A).Homogeneous p a) (hb : (V.grade B).Homogeneous q b) :
    (V.grade (disjointUnion.obj A B)).component false (V.pure A B a b) =
      if p = q then V.pure A B a b else 0 := by
  have h := (V.grade (disjointUnion.obj A B)).component_of_homogeneous
    (V.homogeneous_pure ha hb) false
  cases p <;> cases q <;> simpa using h

/-- Agreement on equal-parity homogeneous pure tensors determines the action
of bounded linear maps on every even vector in the factorized space. -/
theorem ext_on_even_pure {A B : Obj} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {L M : evolution.stateSpace (disjointUnion.obj A B) →L[ℂ] Y}
    (h : ∀ (p : Bool) (a : evolution.stateSpace A) (b : evolution.stateSpace B),
      (V.grade A).Homogeneous p a → (V.grade B).Homogeneous p b →
      L (V.pure A B a b) = M (V.pure A B a b))
    (w : evolution.stateSpace (disjointUnion.obj A B)) (hw : (V.grade (disjointUnion.obj A B)).parity w = w) :
    L w = M w := by
  have hpairs : ∀ (p q : Bool) (a : evolution.stateSpace A) (b : evolution.stateSpace B),
      (V.grade A).Homogeneous p a → (V.grade B).Homogeneous q b →
      L ((V.grade (disjointUnion.obj A B)).component false (V.pure A B a b)) =
        M ((V.grade (disjointUnion.obj A B)).component false (V.pure A B a b)) := by
    intro p q a b ha hb
    rw [V.even_component_pure ha hb]
    split_ifs with hpq
    · subst q
      exact h p a b ha hb
    · simp only [map_zero]
  have hprojected : L.comp ((V.grade (disjointUnion.obj A B)).component false) =
      M.comp ((V.grade (disjointUnion.obj A B)).component false) := by
    apply V.toFactorization.ext_on_pure
    intro x y
    change L ((V.grade (disjointUnion.obj A B)).component false (V.pure A B x y)) =
      M ((V.grade (disjointUnion.obj A B)).component false (V.pure A B x y))
    conv_lhs => rw [← (V.grade A).components_sum x, ← (V.grade B).components_sum y]
    conv_rhs => rw [← (V.grade A).components_sum x, ← (V.grade B).components_sum y]
    simp only [map_add, add_apply]
    rw [hpairs false false _ _ ((V.grade A).homogeneous_component false x)
        ((V.grade B).homogeneous_component false y),
      hpairs false true _ _ ((V.grade A).homogeneous_component false x)
        ((V.grade B).homogeneous_component true y),
      hpairs true false _ _ ((V.grade A).homogeneous_component true x)
        ((V.grade B).homogeneous_component false y),
      hpairs true true _ _ ((V.grade A).homogeneous_component true x)
        ((V.grade B).homogeneous_component true y)]
  have hw' : (V.grade (disjointUnion.obj A B)).component false w = w := by
    simpa only [↓reduceIte] using (V.grade (disjointUnion.obj A B)).component_of_homogeneous
      (show (V.grade (disjointUnion.obj A B)).Homogeneous false w from hw) false
  simpa only [ContinuousLinearMap.comp_apply, hw'] using
    congrArg (fun T : evolution.stateSpace (disjointUnion.obj A B) →L[ℂ] Y => T w) hprojected

end Wormholes.TracePairingData.EuclideanEvolution.GradedFactorization
