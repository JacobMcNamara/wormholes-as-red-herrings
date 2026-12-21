module
public import Wormholes.CylinderContraction
public import Wormholes.GradedFactorization
public import Wormholes.TripleSwap

/-!
# The cylinder state is even

The state |C_A(s)⟩ on A ⊔ Ā is fixed by fermion parity. For
r, s > 0 the action of C_A(r) ⊔ C_{Ā}(r) gives |C_A(s + 2r)⟩.
We also construct the two permutations of tensor factors used
when evaluating contractions with cylinder states.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData.KetBordisms
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {partitionFunction : PartitionFunction reflection} (kets : KetBordisms spatial disjointUnion cylinders)
  (evolution : EuclideanEvolution spatial partitionFunction cylinders)
    (V : evolution.GradedFactorization disjointUnion)


theorem ket_even (A : Obj) (s : ℝ) :
    (V.grade _).parity (kets.cylinderState evolution A s) = kets.cylinderState evolution A s := by
  unfold cylinderState
  rw [V.even_op, V.even_unit]

theorem pair_ketBordism (A : Obj) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    evolution.op (disjointUnion.pair (cylinders.cyl A r) (cylinders.cyl (kets.bar A) r))
      (kets.cylinderState evolution A s) =
      kets.cylinderState evolution A (s + (r + r)) := by
  unfold cylinderState
  rw [← ContinuousLinearMap.comp_apply, ← evolution.comp, kets.slide _ _ _ hs hr,
    ← cylinders.add _ _ _ hr (add_pos hs hr), show r + (s + r) = s + (r + r) by ring]

variable {evolution}

theorem exists_swap_out (A : Obj) :
    ∃ T : evolution.stateSpace (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A) →L[ℂ]
      evolution.stateSpace (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A),
      ∀ x a b, T (V.pure _ A (V.pure A (kets.bar A) a b) x) =
        V.pure _ A (V.pure A (kets.bar A) x b) a := by
  let E := disjointUnion.obj A (kets.bar A)
  refine exists_tripleSwap (V.pure A (kets.bar A)) (V.pure E A).flip
    (V.pure_dense A (kets.bar A)) ?_ (V.pure_inner A (kets.bar A)) ?_
  · convert V.pure_dense E A using 3
    ext z
    exact ⟨fun ⟨x, w, h⟩ => ⟨w, x, h⟩, fun ⟨w, x, h⟩ => ⟨x, w, h⟩⟩
  · intro x y w v
    rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply, V.pure_inner, mul_comm]

theorem exists_swap_bar (A : Obj) :
    ∃ T : evolution.stateSpace (disjointUnion.obj (kets.bar A) (disjointUnion.obj A (kets.bar A))) →L[ℂ]
        evolution.stateSpace (disjointUnion.obj (kets.bar A) (disjointUnion.obj A (kets.bar A))),
      ∀ x a b, T (V.pure (kets.bar A) _ x (V.pure A (kets.bar A) a b)) =
        V.pure (kets.bar A) _ b (V.pure A (kets.bar A) a x) := by
  have hp : (Submodule.span ℂ {(V.pure A (kets.bar A)).flip b a |
      (b : evolution.stateSpace (kets.bar A)) (a : evolution.stateSpace A)}).topologicalClosure = ⊤ := by
    convert V.pure_dense A (kets.bar A) using 3
    ext z
    exact ⟨fun ⟨x, w, h⟩ => ⟨w, x, h⟩, fun ⟨w, x, h⟩ => ⟨x, w, h⟩⟩
  have ip : ∀ x y a b, inner ℂ ((V.pure A (kets.bar A)).flip x a)
      ((V.pure A (kets.bar A)).flip y b) = inner ℂ x y * inner ℂ a b := by
    intro x y a b
    rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply, V.pure_inner, mul_comm]
  obtain ⟨T, h⟩ := exists_tripleSwap (V.pure A (kets.bar A)).flip
    (V.pure (kets.bar A) (disjointUnion.obj A (kets.bar A))) hp (V.pure_dense _ _) ip (V.pure_inner _ _)
  exact ⟨T, fun x a b => h x b a⟩

end Wormholes.TracePairingData.KetBordisms
