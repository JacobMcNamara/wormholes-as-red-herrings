module

public import Wormholes.ConstantCylinderContraction
public import Wormholes.DimensionOneOfExchange

/-!
# When C_A(t) = f for all t > 0, two trace values determine the action of θ_A

Assume the stated contraction identity for f. If ζ(tr_Bord f) = 1,
then dim ℋ̃_A = 1. If also ζ(tr_Bord(θ_A ∘ f)) = −1 and changing the
outgoing identification by θ_A acts as θ_A ⊔ 1 on |f⟩_Bord, then
θ̂_A = −id. The calculation only uses these instances of the
bordism identities, so it applies before proving spin–statistics.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.FunctorialQFT

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps kets}
  (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

/-- One local snake and ordinary trace one force the entire state space
of a constant-cylinder boundary to be a single complex line. -/
theorem line_of_constantCylinder_trace (A : Obj) (f : bordisms.Hom A A)
    (hc : ∀ r : ℝ, 0 < r → cylinders.cyl A r = f)
    (hcontraction : bordisms.comp (bordisms.dag (boundaryOps.insertLeft A f f f))
      (boundaryOps.post (boundaryOps.exchangeOuterLeft A (kets.bar A)) (boundaryOps.insertLeft A f f f)) = f)
    (htrace : partitionFunction.ζ (bordisms.bordismTrace f) = 1) :
    ∃ x : 𝒵.evolution.stateSpace A, ‖x‖ = 1 ∧ ∀ y : 𝒵.evolution.stateSpace A, ∃ c : ℂ, y = c • x := by
  let z := 𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one
  have hz : ‖z‖ = 1 := 𝒵.constantCylinder_ket_norm A f hc htrace
  have hz0 : z ≠ 0 := by
    intro he
    have : (0 : ℝ) = 1 := by simpa only [he, norm_zero] using hz
    norm_num at this
  have heven : (𝒵.grade (disjointUnion.obj A (kets.bar A))).parity z = z := by
    change (𝒵.grade (disjointUnion.obj A (kets.bar A))).parity (𝒵.evolution.op (kets.ketBordism A A f)
      𝒵.evolution.one) = _
    rw [𝒵.even_op, 𝒵.even_unit]
  obtain ⟨p, a, b, ha, hb, hab⟩ := 𝒵.exists_sameParity_coefficient z hz0 heven
  exact exists_unit_spanning_of_exchange
    (𝒵.pure A (kets.bar A))
    (𝒵.gradedFactorization.toFactorization.pure_inner A (kets.bar A))
    (𝒵.pure (disjointUnion.obj A (kets.bar A)) A)
    (𝒵.gradedFactorization.toFactorization.pure_inner (disjointUnion.obj A (kets.bar A)) A)
    (𝒵.map (boundaryOps.exchangeOuterLeft A (kets.bar A))) z hz
    (𝒵.constantCylinder_contraction_inner A f hc hcontraction)
    a b (𝒵.toQFTWithBilinearTensorMap.parityCompTwist (kets.bar A) b) hab
    (fun y => 𝒵.toQFTWithBilinearTensorMap.map_exchangeOuterLeft ha hb y)

/-- The second trace value gives θ̂_A x = −x for the spanning unit
vector x. Use |θ_A ∘ f⟩_Bord = (θ_A ⊔ 1) ∘ |f⟩_Bord. -/
theorem line_neg_twist_of_constantCylinder (A : Obj) (f : bordisms.Hom A A)
    (hc : ∀ r : ℝ, 0 < r → cylinders.cyl A r = f)
    (hcontraction : bordisms.comp (bordisms.dag (boundaryOps.insertLeft A f f f))
      (boundaryOps.post (boundaryOps.exchangeOuterLeft A (kets.bar A)) (boundaryOps.insertLeft A f f f)) = f)
    (hket_twist : boundaryOps.post (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident (kets.bar A)))
      (kets.ketBordism A A f) =
      kets.ketBordism A A (boundaryOps.post (boundaryOps.twist A) f))
    (htrace : partitionFunction.ζ (bordisms.bordismTrace f) = 1)
    (htwist : partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.twist A) f)) = -1) :
    ∃ x : 𝒵.evolution.stateSpace A, ‖x‖ = 1 ∧ (∀ y : 𝒵.evolution.stateSpace A, ∃ c : ℂ, y = c • x) ∧
      𝒵.map (boundaryOps.twist A) x = -x := by
  obtain ⟨x, hx, hspan⟩ := 𝒵.line_of_constantCylinder_trace A f hc hcontraction htrace
  let z := 𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one
  let V := 𝒵.map (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident (kets.bar A)))
  have hz : ‖z‖ = 1 := 𝒵.constantCylinder_ket_norm A f hc htrace
  have hf : bordisms.dag f = f := by
    have h := cylinders.self A 1 one_pos
    rwa [hc 1 one_pos] at h
  have hi : bordisms.comp f f = f := by
    have h := cylinders.add A 1 1 one_pos one_pos
    rw [hc 1 one_pos, hc (1 + 1) (add_pos one_pos one_pos)] at h
    exact h.symm
  have hleft {B : Obj} (g : bordisms.Hom B A) : bordisms.comp f g = g := by
    obtain ⟨r, hr, b, rfl⟩ := cylinders.cut g
    rw [hc r hr, ← bordisms.assoc, hi]
  have hzpost : V z = 𝒵.evolution.op (kets.ketBordism A A (boundaryOps.post (boundaryOps.twist A) f))
    𝒵.evolution.one := by
    change 𝒵.map (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident (kets.bar A)))
      (𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one) = _
    rw [← 𝒵.post, hket_twist]
  have hinner : inner ℂ z (V z) = -1 := by
    rw [hzpost]
    change inner ℂ (𝒵.evolution.op (kets.ketBordism A A f) 𝒵.evolution.one)
      (𝒵.evolution.op (kets.ketBordism A A (boundaryOps.post (boundaryOps.twist A) f)) 𝒵.evolution.one) = -1
    rw [kets.inner_ketBordism 𝒵.evolution, TracePairingData.tracePairing, hf, hleft, htwist]
  refine ⟨x, hx, hspan, ?_⟩
  apply twist_eq_neg_of_spanning (𝒵.pure A (kets.bar A))
    (𝒵.gradedFactorization.toFactorization.pure_dense A (kets.bar A))
    (𝒵.map (boundaryOps.twist A)) V ?_ z hz hinner x hspan
  intro a b
  change 𝒵.map (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident (kets.bar A)))
    (𝒵.tensor A (kets.bar A) (HilbertTensor.pure a b)) = _
  rw [𝒵.pair, 𝒵.ident]
  rfl

end Wormholes.TracePairingData.FunctorialQFT
