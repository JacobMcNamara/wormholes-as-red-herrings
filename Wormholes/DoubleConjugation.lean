module

public import Wormholes.EvenPairs
public import Wormholes.EvenCylinderState
public import Wormholes.CylinderAntiunitary

/-!
# Computing 𝒯̂_{Ā} 𝒯̂_A on the image of Ĉ_A(t)

Attach cylinders with parameter r to the outputs of |C_A(r)⟩_Bord
and exchange the two components with the twist. This gives
|C_{Ā}(3r)⟩_Bord. Since the state is even, the operator formula
for the exchange is needed only on homogeneous vectors of equal
parity, including two odd vectors.

The result at t = 3r is the operator of `double A t`. In
`Gluing.doubleData` this is C_A(t) followed by the identification
of A with Ā̄. The proof keeps the target Ā̄ explicit.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.KetBordisms

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
    bordisms.CylinderSemigroup} {partitionFunction : PartitionFunction reflection}

/-- The identification of A with Ā̄ after a cylinder, and the
exchange identity for |C_A(r)⟩_Bord. -/
structure DoubleData (kets : KetBordisms spatial disjointUnion cylinders) where
  double : ∀ A, ℝ → bordisms.Hom A (kets.bar (kets.bar A))
  exchange : ∀ A, ℝ → bordisms.Hom (disjointUnion.obj A (kets.bar A)) (disjointUnion.obj (kets.bar A)
    (kets.bar (kets.bar A)))
  add : ∀ A r t, 0 < r → 0 < t →
    double A (r + t) = bordisms.comp (double A r) (cylinders.cyl A t)
  exchange_cylinderKet : ∀ A r, 0 < r →
    bordisms.comp (exchange A r) (kets.ketBordism A A (cylinders.cyl A r)) =
      kets.ketBordism (kets.bar A) (kets.bar A) (cylinders.cyl (kets.bar A) (r + (r + r)))

namespace DoubleData

variable {kets : KetBordisms spatial disjointUnion cylinders} (D : DoubleData kets)
  (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders)
    (V : evolution.GradedFactorization disjointUnion)

/-- The exchange operator on homogeneous vectors of equal parity. -/
def ExchangeLaw : Prop :=
  ∀ A r, 0 < r → ∀ (p : Bool) (a : evolution.stateSpace A) (b : evolution.stateSpace (kets.bar A)),
    (V.grade A).Homogeneous p a → (V.grade (kets.bar A)).Homogeneous p b →
    evolution.op (D.exchange A r) (V.pure A (kets.bar A) a b) =
      V.pure (kets.bar A) (kets.bar (kets.bar A)) (evolution.op (cylinders.cyl (kets.bar A) r) b)
        (evolution.op (D.double A r) a)

theorem exchange_ketBordism (A : Obj) (r : ℝ) (hr : 0 < r) :
    evolution.op (D.exchange A r) (kets.cylinderState evolution A r) =
      kets.cylinderState evolution (kets.bar A) (r + (r + r)) := by
  unfold cylinderState
  rw [← ContinuousLinearMap.comp_apply, ← evolution.comp, D.exchange_cylinderKet A r hr]

/-- Move an exchange from an even vector to a pure test vector. -/
theorem inner_exchange_even (hEx : D.ExchangeLaw evolution V) (A : Obj) (r : ℝ) (hr : 0 < r)
    (x : evolution.stateSpace (kets.bar A)) (z : evolution.stateSpace (kets.bar (kets.bar A)))
      (w : evolution.stateSpace (disjointUnion.obj A (kets.bar A)))
    (hw : (V.grade _).parity w = w) :
    inner ℂ (V.pure _ _ x z) (evolution.op (D.exchange A r) w) =
      inner ℂ (V.pure _ _ ((evolution.op (D.double A r)).adjoint z)
        (evolution.op (cylinders.cyl (kets.bar A) r) x)) w := by
  refine V.ext_on_even_pure
    (L := (innerSL ℂ (V.pure _ _ x z)).comp (evolution.op (D.exchange A r)))
    (M := innerSL ℂ (V.pure _ _ ((evolution.op (D.double A r)).adjoint z)
      (evolution.op (cylinders.cyl (kets.bar A) r) x))) ?_ w hw
  intro p a b ha hb
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hEx A r hr p a b ha hb,
    V.pure_inner, ContinuousLinearMap.adjoint_inner_left]
  rw [← ContinuousLinearMap.adjoint_inner_left (evolution.op (cylinders.cyl (kets.bar A) r)),
    ← evolution.adjoint, cylinders.self _ _ hr, mul_comm]

/-- The operator of `double A t` is 𝒯̂_{Ā} 𝒯̂_A Ĉ_A(t) for t > 0. -/
theorem double_conjugation (hSnake : kets.Snake evolution V.toFactorization) (hEx : D.ExchangeLaw evolution V)
    (A : Obj) (t : ℝ) (ht : 0 < t) (y : evolution.stateSpace A) :
    evolution.op (D.double A t) y =
      kets.antiunitary evolution V.toFactorization hSnake (kets.bar A)
        (kets.antiunitary evolution V.toFactorization hSnake A (evolution.op (cylinders.cyl A t) y)) := by
  let r := t / 3
  have hr : 0 < r := div_pos ht (by norm_num)
  have h3 : r + (r + r) = t := by unfold r; ring
  rw [← h3]
  apply ext_inner_left ℂ
  intro z
  have h := D.inner_exchange_even evolution V hEx A r hr
    (kets.antiunitary evolution V.toFactorization hSnake A y) z _ (kets.ket_even evolution V A r)
  rw [D.exchange_ketBordism evolution A r hr, ← kets.inner_contraction evolution V.toFactorization (kets.bar A),
    kets.contraction_eq_antiunitary_cylinder evolution V.toFactorization hSnake (kets.bar A)
      (add_pos hr (add_pos hr hr)),
    kets.antiunitary_cylinder evolution V.toFactorization hSnake A _ (add_pos hr (add_pos hr hr)),
    kets.antiunitary_cylinder evolution V.toFactorization hSnake A r hr] at h
  unfold cylinderState at h
  rw [kets.antiunitary_coefficient evolution V.toFactorization hSnake A r hr,
    ContinuousLinearMap.adjoint_inner_left] at h
  rw [D.add A _ _ hr (add_pos hr hr), cylinders.add A r r hr hr, evolution.comp, evolution.comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact h.symm

end DoubleData
end Wormholes.TracePairingData.KetBordisms
