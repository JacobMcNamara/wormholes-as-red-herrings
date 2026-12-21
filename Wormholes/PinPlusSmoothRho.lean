module

public import Wormholes.PinPlusSmoothLift
public import Wormholes.PinPlusOverlap

/-!
# Smooth dependence of the stabilized π rotations

The formula for the π rotations is a polynomial in the normal and the
chosen local determinant vector. Both are allowed to vary.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)
local notation "StabilizedSpace" => Stabilized V L


namespace SmoothAxis

variable (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def inl : X →ₗ[ℝ] WithLp 2 (X × Y) where
  toFun := left
  map_add' x y := by simp [left, ← WithLp.toLp_add]
  map_smul' c x := by simp [left, ← WithLp.toLp_smul]

def inr : Y →ₗ[ℝ] WithLp 2 (X × Y) where
  toFun := right
  map_add' x y := by simp [right, ← WithLp.toLp_add]
  map_smul' c x := by simp [right, ← WithLp.toLp_smul]

end SmoothAxis

open SmoothAxis

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ L]

theorem rho_smooth {n : M → V} {a : M → L}
    (hn : ContMDiffOn smoothModel 𝓘(ℝ, V) ∞ n s) (ha : ContMDiffOn smoothModel 𝓘(ℝ, L) ∞ a s) :
    ScalarSmoothOn smoothModel (fun x => rho (n x) (a x)) s := by
  let B := WithLp 2 (L × L)
  let D := WithLp 2 (L × WithLp 2 (L × L))
  have u := (scalarSmoothOn_iff n).mpr hn
  have v := (scalarSmoothOn_iff a).mpr ha
  let j := ι (form StabilizedSpace)
  have h₀ := (u.linear (inl V D)).linear j
  have h₁ := ((v.linear (inl L B)).linear (inr V D)).linear j
  have h₂ := (((v.linear (inl L L)).linear (inr L B)).linear (inr V D)).linear j
  have h₃ := (((v.linear (inr L L)).linear (inr L B)).linear (inr V D)).linear j
  exact clifford_mul_smooth (clifford_mul_smooth h₀ h₁) (clifford_mul_smooth h₂ h₃)

end Wormholes.PinPlus
