module

public import Wormholes.ConstantCylinderTwist
public import Wormholes.SpinReflection

/-!
# Testing a prescribed square for antiunitaries when the cylinder is constant

Suppose C_A(t) = f and C_{Ā}(t) = f′ for all t > 0. Assume
the contraction and ket identities for f and the two trace values
ζ(tr_Bord f) = 1 and ζ(tr_Bord(θ_A ∘ f)) = −1, as in (6.21).
Then dim ℋ̃_A = 1 and θ̂_A = −id. Now suppose
r ∶ A → Ā and s ∶ Ā → Ā̄ satisfy s ∘ r = κ ∘ θ_A for a prescribed
κ ∶ A → Ā̄. Antiunitaries T ∶ ℋ̃_A → ℋ̃_{Ā} and V ∶ ℋ̃_{Ā} → ℋ̃_{Ā̄}
cannot satisfy both ŝ T = V r̂ and V T = κ̂.

This is a conditional test in an auxiliary bordism system. The
maps r, s and the identification κ are given here. In the spin
example the equation for the composite follows from the frame lift.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.FunctorialQFT

universe i h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps.{i} kets}
  (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

/-- The two trace values imply dim ℋ̃_A = 1 and θ̂_A = −id. -/
theorem finrank_one_neg_twist_of_constantCylinder (A : Obj) (f : bordisms.Hom A A)
    (hc : ∀ t : ℝ, 0 < t → cylinders.cyl A t = f)
    (hcontraction : bordisms.comp (bordisms.dag (boundaryOps.insertLeft A f f f))
      (boundaryOps.post (boundaryOps.exchangeOuterLeft A (kets.bar A)) (boundaryOps.insertLeft A f f f)) = f)
    (hket_twist : boundaryOps.post (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident (kets.bar A)))
      (kets.ketBordism A A f) =
      kets.ketBordism A A (boundaryOps.post (boundaryOps.twist A) f))
    (htrace : partitionFunction.ζ (bordisms.bordismTrace f) = 1)
    (htwist : partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.twist A) f)) = -1) :
    Module.finrank ℂ (𝒵.evolution.stateSpace A) = 1 ∧ ∀ x, 𝒵.map (boundaryOps.twist A) x = -x := by
  obtain ⟨x, hx, hspan, hodd⟩ :=
    𝒵.line_neg_twist_of_constantCylinder A f hc hcontraction hket_twist htrace htwist
  have hx0 : x ≠ 0 := by
    intro he
    have : (0 : ℝ) = 1 := by simpa only [he, norm_zero] using hx
    norm_num at this
  constructor
  · apply finrank_eq_one_iff'.2
    refine ⟨x, hx0, ?_⟩
    intro y
    obtain ⟨c, hc⟩ := hspan y
    exact ⟨c, hc.symm⟩
  · intro y
    obtain ⟨c, rfl⟩ := hspan y
    rw [map_smul, hodd, smul_neg]

/-- By (4.8), intertwining the two cylinders with their outgoing
identifications r and s implies ŝ T = V r̂. -/
theorem constantCylinder_natural_relabel (A : Obj)
    (f : bordisms.Hom A A) (fbar : bordisms.Hom (kets.bar A) (kets.bar A))
    (hc : ∀ t : ℝ, 0 < t → cylinders.cyl A t = f)
    (hcbar : ∀ t : ℝ, 0 < t → cylinders.cyl (kets.bar A) t = fbar)
    (r : boundaryOps.Iso A (kets.bar A)) (s : boundaryOps.Iso (kets.bar A) (kets.bar (kets.bar A)))
    (T : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar A))
    (V : 𝒵.evolution.stateSpace (kets.bar A) ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar (kets.bar A)))
    (hn : ∀ x, 𝒵.evolution.op (boundaryOps.post s fbar) (T x) = V (𝒵.evolution.op (boundaryOps.post r f) x))
    (x : 𝒵.evolution.stateSpace A) : 𝒵.map s (T x) = V (𝒵.map r x) := by
  simpa only [𝒵.post, 𝒵.constantCylinder_apply A f hc,
    𝒵.constantCylinder_apply (kets.bar A) fbar hcbar] using hn x

/-- The equation ŝ r̂ = κ̂ θ̂_A on states suffices. -/
theorem constantCylinder_no_pair_with_prescribed_square_of_map (A : Obj)
    (f : bordisms.Hom A A) (fbar : bordisms.Hom (kets.bar A) (kets.bar A))
    (hc : ∀ t : ℝ, 0 < t → cylinders.cyl A t = f)
    (hcbar : ∀ t : ℝ, 0 < t → cylinders.cyl (kets.bar A) t = fbar)
    (hcontraction : bordisms.comp (bordisms.dag (boundaryOps.insertLeft A f f f))
      (boundaryOps.post (boundaryOps.exchangeOuterLeft A (kets.bar A)) (boundaryOps.insertLeft A f f f)) = f)
    (hket_twist : boundaryOps.post (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident (kets.bar A)))
      (kets.ketBordism A A f) =
      kets.ketBordism A A (boundaryOps.post (boundaryOps.twist A) f))
    (htrace : partitionFunction.ζ (bordisms.bordismTrace f) = 1)
    (htwist : partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.twist A) f)) = -1)
    (κ : boundaryOps.Iso A (kets.bar (kets.bar A)))
    (r : boundaryOps.Iso A (kets.bar A)) (s : boundaryOps.Iso (kets.bar A) (kets.bar (kets.bar A)))
    (hsquare : ∀ x, 𝒵.map s (𝒵.map r x) = 𝒵.map κ (𝒵.map (boundaryOps.twist A) x))
    (T : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar A))
    (V : 𝒵.evolution.stateSpace (kets.bar A) ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar (kets.bar A)))
    (hn : ∀ x, 𝒵.evolution.op (boundaryOps.post s fbar) (T x) = V (𝒵.evolution.op (boundaryOps.post r f) x))
    (hi : ∀ x, V (T x) = 𝒵.map κ x) : False := by
  obtain ⟨dim, odd⟩ := 𝒵.finrank_one_neg_twist_of_constantCylinder A f hc hcontraction hket_twist htrace htwist
  refine no_involutive_reflection_on_line dim (𝒵.map r) (𝒵.map s) (𝒵.map κ)
    T V (𝒵.constantCylinder_natural_relabel A f fbar hc hcbar r s T V hn) hi ?_
  intro x
  rw [hsquare, odd, map_neg]

/-- The obstruction for s ∘ r = κ ∘ θ_A and the prescribed square V T = κ̂. -/
theorem constantCylinder_no_pair_with_prescribed_square (A : Obj)
    (f : bordisms.Hom A A) (fbar : bordisms.Hom (kets.bar A) (kets.bar A))
    (hc : ∀ t : ℝ, 0 < t → cylinders.cyl A t = f)
    (hcbar : ∀ t : ℝ, 0 < t → cylinders.cyl (kets.bar A) t = fbar)
    (hcontraction : bordisms.comp (bordisms.dag (boundaryOps.insertLeft A f f f))
      (boundaryOps.post (boundaryOps.exchangeOuterLeft A (kets.bar A)) (boundaryOps.insertLeft A f f f)) = f)
    (hket_twist : boundaryOps.post (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident (kets.bar A)))
      (kets.ketBordism A A f) =
      kets.ketBordism A A (boundaryOps.post (boundaryOps.twist A) f))
    (htrace : partitionFunction.ζ (bordisms.bordismTrace f) = 1)
    (htwist : partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.twist A) f)) = -1)
    (κ : boundaryOps.Iso A (kets.bar (kets.bar A)))
    (r : boundaryOps.Iso A (kets.bar A)) (s : boundaryOps.Iso (kets.bar A) (kets.bar (kets.bar A)))
    (hsquare : boundaryOps.comp s r = boundaryOps.comp κ (boundaryOps.twist A))
    (T : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar A))
    (V : 𝒵.evolution.stateSpace (kets.bar A) ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar (kets.bar A)))
    (hn : ∀ x, 𝒵.evolution.op (boundaryOps.post s fbar) (T x) = V (𝒵.evolution.op (boundaryOps.post r f) x))
    (hi : ∀ x, V (T x) = 𝒵.map κ x) : False := by
  apply 𝒵.constantCylinder_no_pair_with_prescribed_square_of_map A f fbar hc hcbar hcontraction hket_twist
    htrace htwist κ r s ?_ T V hn hi
  intro x
  rw [← 𝒵.comp, hsquare, 𝒵.comp]

end Wormholes.TracePairingData.FunctorialQFT

namespace Wormholes.TracePairingData.BoundaryOps.SpinReflection

universe i h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps.{i} kets} {A : Obj}
  (spinReflection : boundaryOps.SpinReflection A) (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

/-- The spin frame lift supplies the equation for the composite of the boundary isomorphisms. -/
theorem constantCylinder_no_pair_with_prescribed_square (frameLift : spinReflection.FrameLift)
    (f : bordisms.Hom A A) (fbar : bordisms.Hom (kets.bar A) (kets.bar A))
    (hc : ∀ t : ℝ, 0 < t → cylinders.cyl A t = f)
    (hcbar : ∀ t : ℝ, 0 < t → cylinders.cyl (kets.bar A) t = fbar)
    (hcontraction : bordisms.comp (bordisms.dag (boundaryOps.insertLeft A f f f))
      (boundaryOps.post (boundaryOps.exchangeOuterLeft A (kets.bar A)) (boundaryOps.insertLeft A f f f)) = f)
    (hket_twist : boundaryOps.post (boundaryOps.pair (boundaryOps.twist A) (boundaryOps.ident (kets.bar A)))
      (kets.ketBordism A A f) =
      kets.ketBordism A A (boundaryOps.post (boundaryOps.twist A) f))
    (htrace : partitionFunction.ζ (bordisms.bordismTrace f) = 1)
    (htwist : partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.twist A) f)) = -1)
    (κ : boundaryOps.Iso A (kets.bar (kets.bar A)))
    (T : 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar A))
    (V : 𝒵.evolution.stateSpace (kets.bar A) ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (kets.bar (kets.bar A)))
    (hn : ∀ x, 𝒵.evolution.op (boundaryOps.post (boundaryOps.comp κ spinReflection.conjugateReflection) fbar)
      (T x) =
      V (𝒵.evolution.op (boundaryOps.post spinReflection.reflection f) x))
    (hi : ∀ x, V (T x) = 𝒵.map κ x) : False := by
  apply 𝒵.constantCylinder_no_pair_with_prescribed_square_of_map A f fbar hc hcbar hcontraction hket_twist
    htrace htwist κ spinReflection.reflection (boundaryOps.comp κ spinReflection.conjugateReflection) ?_ T
      V hn hi
  intro x
  rw [𝒵.comp, ← 𝒵.comp spinReflection.conjugateReflection spinReflection.reflection,
    spinReflection.square frameLift]

end Wormholes.TracePairingData.BoundaryOps.SpinReflection
