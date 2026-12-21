module
public import Wormholes.EvenCylinderState
public import Wormholes.EvenPairs

/-!
# Exchanging the outer factors of a tensor with an even pair

For parities p,p,q the Koszul sign for the permutation (13) is
(−1)^(p² + 2pq). Twisting the second factor contributes (−1)^p,
so the signs cancel. For q,p,p the twist acts on the third factor.
By density the exchange formula extends to every cylinder ket,
which is even.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData.KetBordisms
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {partitionFunction : PartitionFunction reflection} (kets : KetBordisms spatial disjointUnion cylinders)
  (evolution : EuclideanEvolution spatial partitionFunction cylinders)
    (V : evolution.GradedFactorization disjointUnion)


def ExchangeCylindersLeft (A : Obj) (r : ℝ) (D : evolution.stateSpace (disjointUnion.obj (disjointUnion.obj A
    (kets.bar A)) A) →L[ℂ] evolution.stateSpace (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A)) :
    Prop :=
  ∀ (x : evolution.stateSpace A) (p : Bool) (a : evolution.stateSpace A) (b : evolution.stateSpace (kets.bar A)),
    (V.grade A).Homogeneous p a → (V.grade (kets.bar A)).Homogeneous p b →
    D ((V.pure (disjointUnion.obj A (kets.bar A)) A).flip x (V.pure A (kets.bar A) a b)) =
      (V.pure (disjointUnion.obj A (kets.bar A)) A).flip (evolution.op (cylinders.cyl A r) a)
        (V.pure A (kets.bar A) (evolution.op (cylinders.cyl A r) x) (evolution.op (cylinders.cyl
        (kets.bar A) r) b))

theorem exchangeCylindersLeft_ketBordism (A : Obj)
    (T : evolution.stateSpace (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A) →L[ℂ]
      evolution.stateSpace (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A))
    (ht : ∀ x a b, T ((V.pure (disjointUnion.obj A (kets.bar A)) A).flip x (V.pure A (kets.bar A) a b)) =
      (V.pure (disjointUnion.obj A (kets.bar A)) A).flip a (V.pure A (kets.bar A) x b))
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (D : evolution.stateSpace (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A) →L[ℂ]
      evolution.stateSpace (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A))
      (hd : kets.ExchangeCylindersLeft evolution V A r D) (x : evolution.stateSpace A) :
    D ((V.pure (disjointUnion.obj A (kets.bar A)) A).flip x (kets.cylinderState evolution A s)) =
      T ((V.pure (disjointUnion.obj A (kets.bar A)) A).flip (evolution.op (cylinders.cyl A r) x)
        (kets.cylinderState evolution A (s + (r + r)))) := by
  rw [← kets.pair_ketBordism evolution A hr hs]
  let q := (V.pure (disjointUnion.obj A (kets.bar A)) A).flip
  let c := evolution.op (disjointUnion.pair (cylinders.cyl A r) (cylinders.cyl (kets.bar A) r))
  refine V.ext_on_even_pure (L := D.comp (q x))
    (M := T.comp ((q (evolution.op (cylinders.cyl A r) x)).comp c)) ?_ _ (kets.ket_even evolution V A s)
  intro p a b ha hb
  simp only [q, c, ContinuousLinearMap.comp_apply, V.naturality]
  rw [ht]
  exact hd x p a b ha hb


def ExchangeCylindersRight (A : Obj) (r : ℝ) (D : evolution.stateSpace (disjointUnion.obj (kets.bar A)
    (disjointUnion.obj A (kets.bar A))) →L[ℂ] evolution.stateSpace (disjointUnion.obj (kets.bar A)
    (disjointUnion.obj A (kets.bar A)))) : Prop :=
  ∀ (x : evolution.stateSpace (kets.bar A)) (p : Bool) (a : evolution.stateSpace A)
    (b : evolution.stateSpace (kets.bar A)),
    (V.grade A).Homogeneous p a → (V.grade (kets.bar A)).Homogeneous p b →
    D ((V.pure (kets.bar A) (disjointUnion.obj A (kets.bar A))) x (V.pure A (kets.bar A) a b)) =
      (V.pure (kets.bar A) (disjointUnion.obj A (kets.bar A))) (evolution.op (cylinders.cyl (kets.bar A) r) b)
        (V.pure A (kets.bar A) (evolution.op (cylinders.cyl A r) a) (evolution.op (cylinders.cyl
        (kets.bar A) r) x))

theorem exchangeCylindersRight_ketBordism (A : Obj)
    (T : evolution.stateSpace (disjointUnion.obj (kets.bar A) (disjointUnion.obj A (kets.bar A))) →L[ℂ]
      evolution.stateSpace (disjointUnion.obj (kets.bar A) (disjointUnion.obj A (kets.bar A))))
    (ht : ∀ x a b, T ((V.pure (kets.bar A) (disjointUnion.obj A (kets.bar A))) x (V.pure A (kets.bar A) a b)) =
      (V.pure (kets.bar A) (disjointUnion.obj A (kets.bar A))) b (V.pure A (kets.bar A) a x))
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (D : evolution.stateSpace (disjointUnion.obj (kets.bar A) (disjointUnion.obj A (kets.bar A))) →L[ℂ]
      evolution.stateSpace (disjointUnion.obj (kets.bar A) (disjointUnion.obj A (kets.bar A))))
      (hd : kets.ExchangeCylindersRight evolution V A r D) (x : evolution.stateSpace (kets.bar A)) :
    D ((V.pure (kets.bar A) (disjointUnion.obj A (kets.bar A))) x (kets.cylinderState evolution A s)) =
      T ((V.pure (kets.bar A) (disjointUnion.obj A (kets.bar A))) (evolution.op (cylinders.cyl
        (kets.bar A) r) x) (kets.cylinderState evolution A (s + (r + r)))) := by
  rw [← kets.pair_ketBordism evolution A hr hs]
  let q := (V.pure (kets.bar A) (disjointUnion.obj A (kets.bar A)))
  let c := evolution.op (disjointUnion.pair (cylinders.cyl A r) (cylinders.cyl (kets.bar A) r))
  refine V.ext_on_even_pure (L := D.comp (q x))
    (M := T.comp ((q (evolution.op (cylinders.cyl (kets.bar A) r) x)).comp c)) ?_ _ (kets.ket_even evolution
      V A s)
  intro p a b ha hb
  simp only [q, c, ContinuousLinearMap.comp_apply, V.naturality]
  rw [ht]
  exact hd x p a b ha hb

end Wormholes.TracePairingData.KetBordisms
