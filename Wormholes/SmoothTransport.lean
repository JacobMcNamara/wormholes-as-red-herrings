module

public import Wormholes.SmoothTransportBase

/-!
# Transport signs along paths in a principal double covering

For a continuous path and specified lifts of its two endpoints, the sign
is determined by lifting from the initial lift and comparing the resulting
endpoint with the target lift. The construction uses Mathlib's covering
path lifting, not an assumed abstract transport operation.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [MulAction ℤˣ E] {π : E → X} (hp : IsQuotientCoveringMap π ℤˣ)

/-- The sign of transport from `a` along `γ`, relative to the endpoint lift `b`. -/
def transportSign {x y : X} (γ : Path x y)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) : ℤˣ :=
  classSign hp (.mk γ) a b

/-- The defining sign is the deck transformation comparing the lifted endpoint
with the specified endpoint lift. -/
theorem transportSign_lift_endpoint {x y : X} (γ : Path x y)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) :
    hp.isCoveringMap.liftPath γ (a : E) (γ.source.trans a.property.symm) 1 =
      transportSign hp γ a b • (b : E) :=
  (classSign_spec hp (.mk γ) a b).symm

/-- Any continuous lift with the prescribed initial point computes the same sign. -/
theorem transportSign_of_lift {x y : X} (γ : Path x y)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (r : ℤˣ)
    (Γ : C(unitInterval, E)) (hΓ : π ∘ Γ = γ)
    (h₀ : Γ 0 = (a : E)) (h₁ : Γ 1 = r • (b : E)) :
    transportSign hp γ a b = r := by
  apply hp.isCancelSMul.right_cancel _ _ (b : E)
  calc
    transportSign hp γ a b • (b : E) = (endpoint hp (.mk γ) a : E) :=
      classSign_spec hp (.mk γ) a b
    _ = Γ 1 := hp.isCoveringMap.monodromy_eq_apply_one hΓ h₀
    _ = r • (b : E) := h₁

/-- Constant-path transport with the same endpoint lift has positive sign. -/
@[simp] theorem transportSign_refl {x : X} (a : π ⁻¹' {x}) :
    transportSign hp (Path.refl x) a a = 1 :=
  classSign_refl hp a

/-- Concatenating paths multiplies their transport signs. -/
theorem transportSign_trans {x y z : X} (γ : Path x y) (δ : Path y z)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (c : π ⁻¹' {z}) :
    transportSign hp (γ.trans δ) a c =
      transportSign hp γ a b * transportSign hp δ b c :=
  classSign_trans hp (.mk γ) (.mk δ) a b c

/-- Reversal inverts the transport sign and exchanges the two endpoint lifts. -/
theorem transportSign_symm {x y : X} (γ : Path x y)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) :
    transportSign hp γ.symm b a = (transportSign hp γ a b)⁻¹ :=
  classSign_symm hp (.mk γ) a b

/-- For a double cover each sign is its own inverse. -/
theorem transportSign_reverse {x y : X} (γ : Path x y)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) :
    transportSign hp γ.symm b a = transportSign hp γ a b := by
  rw [transportSign_symm, Int.units_inv_eq_self]

/-- Independently relabeling the initial and final lifts changes transport
by the corresponding source and inverse-target deck signs. -/
theorem transportSign_relabel {x y : X} (γ : Path x y)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (r s : ℤˣ) :
    transportSign hp γ (relabelLift hp r a) (relabelLift hp s b) =
      r * transportSign hp γ a b * s⁻¹ :=
  classSign_relabel hp (.mk γ) a b r s

/-- The endpoint-relabeling formula in the two-sign notation. -/
theorem transportSign_relabel_signs {x y : X} (γ : Path x y)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (r s : ℤˣ) :
    transportSign hp γ (relabelLift hp r a) (relabelLift hp s b) =
      r * s * transportSign hp γ a b := by
  rw [transportSign_relabel, Int.units_inv_eq_self]
  ac_rfl

/-- Homotopies fixing the endpoints preserve transport between specified lifts. -/
theorem transportSign_homotopic {x y : X} {γ δ : Path x y} (H : γ.Homotopic δ)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) :
    transportSign hp γ a b = transportSign hp δ a b :=
  congrArg (fun q => classSign hp q a b) (Path.Homotopic.Quotient.eq.mpr H)

/-- The sign of a closed loop does not depend on its chosen initial lift. -/
theorem transportSign_loop_independent {x : X} (γ : Path x x)
    (a b : π ⁻¹' {x}) : transportSign hp γ a a = transportSign hp γ b b :=
  classSign_loop_independent hp (.mk γ) a b

end Wormholes.SmoothOne
