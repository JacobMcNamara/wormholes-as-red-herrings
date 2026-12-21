module

public import Wormholes.BoundaryOps

/-!
# A spatial reflection and the spin frames over a fixed point

The hypotheses concern the 𝓧-isomorphisms and their action on the
base and on frames. In the two-dimensional calculation at the fixed
point, the spin cover is the squaring map on the circle. The derivative
is rotation by π, so the square of either lift acts by −1.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

universe i a b

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflectionData : ReflectionData Closed Obj} {bordisms : TracePairingData reflectionData}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps.{i} kets} {A : Obj}

/-- Local data for a reflection r : A → Ā and its conjugate c : Ā → A,
using the identification of the double conjugate with A. Write A^∨ for
A with its arrow of time reversed. Here `dualR` denotes the inverse dual
of r. The equations express compatibility with ρ and the identity for
two successive Hermitian structures. The twist enters the conclusion. -/
structure SpinReflection (boundaryOps : BoundaryOps.{i} kets) (A : Obj) where
  dual : Obj
  dualBar : Obj
  reflection : boundaryOps.Iso A (kets.bar A)
  conjugateReflection : boundaryOps.Iso (kets.bar A) A
  rho : boundaryOps.Iso A dualBar
  rhoOnConjugate : boundaryOps.Iso (kets.bar A) dual
  inverseDualReflection : boundaryOps.Iso dual dualBar
  rhoOnConjugateDual : boundaryOps.Iso dualBar A
  unitary : boundaryOps.comp inverseDualReflection rhoOnConjugate = boundaryOps.comp rho conjugateReflection
  rho_dual : boundaryOps.comp rhoOnConjugateDual rho = boundaryOps.ident A

namespace SpinReflection

variable (spinReflection : boundaryOps.SpinReflection A)

/-- The composite A → Ā → A^∨ of r and ρ_{Ā}. -/
def rhoAfterReflection : boundaryOps.Iso A spinReflection.dual :=
    boundaryOps.comp spinReflection.rhoOnConjugate spinReflection.reflection

/-- The composite A^∨ → Ā^∨ → A of the inverse dual of r and ρ_{Ā^∨}. -/
def dualReflectionThenRho : boundaryOps.Iso spinReflection.dual A :=
    boundaryOps.comp spinReflection.rhoOnConjugateDual spinReflection.inverseDualReflection

/-- The boundary identifications act both on points and on frames. -/
structure Action (boundaryOps : BoundaryOps.{i} kets) where
  point : Obj → Type a
  act : ∀ {X Y}, boundaryOps.Iso X Y → point X → point Y
  ident : ∀ (X : Obj) x, act (boundaryOps.ident X) x = x
  comp : ∀ {X Y Z} (u : boundaryOps.Iso Y Z) (v : boundaryOps.Iso X Y) x,
    act (boundaryOps.comp u v) x = act u (act v x)

/-- Compare the two actions of the boundary identifications before taking derivatives. -/
theorem compare (action : Action boundaryOps) (x : action.point A) :
    action.act (boundaryOps.comp spinReflection.conjugateReflection spinReflection.reflection) x =
      action.act spinReflection.dualReflectionThenRho (action.act spinReflection.rhoAfterReflection x) := by
  unfold dualReflectionThenRho rhoAfterReflection
  rw [action.comp, action.comp spinReflection.rhoOnConjugateDual,
    action.comp spinReflection.rhoOnConjugate, ← action.comp spinReflection.inverseDualReflection,
    spinReflection.unitary, action.comp spinReflection.rho, ← action.comp spinReflection.rhoOnConjugateDual,
      spinReflection.rho_dual, action.ident]

/-- On points, the two composites act by mutually inverse maps. Over a
fixed point, in the indicated frames they act by the same lift of the
rotation by π. The twist acts by the nontrivial deck transformation.
A lift is determined by its action on the base and on one spin frame. -/
structure FrameLift (spinReflection : boundaryOps.SpinReflection A) where
  base : Action.{i,a} boundaryOps
  frames : Action.{i,b} boundaryOps
  reflection : base.point A ≃ base.point spinReflection.dual
  base_forward : ∀ x, base.act spinReflection.rhoAfterReflection x = reflection x
  base_backward : ∀ x, base.act spinReflection.dualReflectionThenRho x = reflection.symm x
  base_deck : ∀ x, base.act (boundaryOps.twist A) x = x
  atFrame : Circle → frames.point A
  atDual : Circle → frames.point spinReflection.dual
  detect : ∀ u v : boundaryOps.Iso A A, (∀ x, base.act u x = base.act v x) →
    frames.act u (atFrame 1) = frames.act v (atFrame 1) → u = v
  lift : Circle → Circle
  equivariant : ∀ z w, lift (z * w) = lift z * w
  cover : ∀ z : Circle, (lift z : ℂ) ^ 2 = -((z : ℂ) ^ 2)
  forward : ∀ z, frames.act spinReflection.rhoAfterReflection (atFrame z) = atDual (lift z)
  backward : ∀ z, frames.act spinReflection.dualReflectionThenRho (atDual z) = atFrame (lift z)
  deck : frames.act (boundaryOps.twist A) (atFrame 1) = atFrame (-1)

/-- Both lifts of rotation by π square to the nontrivial deck transformation. -/
theorem FrameLift.lift_twice {spinReflection : boundaryOps.SpinReflection A} (frameLift :
    spinReflection.FrameLift) (z : Circle) :
    frameLift.lift (frameLift.lift z) = -z := by
  have h (w : Circle) : frameLift.lift w = frameLift.lift 1 * w := by
    simpa only [one_mul] using frameLift.equivariant 1 w
  rw [h (frameLift.lift z), h z, ← mul_assoc, ← pow_two]
  apply Circle.ext
  simp only [Circle.coe_mul, Circle.coe_pow, frameLift.cover, Circle.coe_one, one_pow,
    neg_mul, one_mul, Circle.coe_neg]

/-- The composite acts as the identity on the whole underlying germ. -/
theorem square_base (frameLift : spinReflection.FrameLift) (x : frameLift.base.point A) :
    frameLift.base.act (boundaryOps.comp spinReflection.conjugateReflection spinReflection.reflection) x =
      x := by
  rw [spinReflection.compare frameLift.base, frameLift.base_forward, frameLift.base_backward,
    Equiv.symm_apply_apply]

/-- Conjugating the reflection and composing gives the deck transformation. -/
theorem square (frameLift : spinReflection.FrameLift) : boundaryOps.comp spinReflection.conjugateReflection
    spinReflection.reflection = boundaryOps.twist A := by
  apply frameLift.detect
  · intro x
    rw [spinReflection.square_base frameLift, frameLift.base_deck]
  · rw [spinReflection.compare frameLift.frames, frameLift.forward, frameLift.backward, frameLift.lift_twice,
      frameLift.deck]

end SpinReflection
end Wormholes.TracePairingData.BoundaryOps
