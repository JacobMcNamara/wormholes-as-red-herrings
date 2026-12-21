module

public import Wormholes.BUThermalKernel

/-!
# Changing the boundary identification when closing a bordism

Let m map the boundary isomorphisms into a groupoid. For u, v ∶ A → W
with m(u) = m(v), compare ζ on the traces of g ∘ u ∘ f and g ∘ v ∘ f
for f ∶ X → A and g ∶ W → X. Equality for all such f, g, u, v is
equivalent to the condition on C_A(s) in `ThermalKernel`. In particular,
that condition is independent of the choice of s > 0.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

open Filter
open scoped Topology

open CategoryTheory

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (partitionFunction : PartitionFunction reflection) (symmetricLaws : boundaryOps.SymmetricLaws)
    (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (traceFolds : bordisms.TraceFolds) {A B : Obj}

local notation "boundaryAction" => boundaryGeometry.action
local notation "ketBoundaryIsos" => symmetricLaws.ketBoundaryIsos

variable {C : Type*} [Groupoid C] (Y : Obj → C)
  (m : ∀ {X W}, boundaryOps.Iso X W → (Y X ⟶ Y W))
  (hc : ∀ {X W disjointUnion} (u : boundaryOps.Iso W disjointUnion) (v : boundaryOps.Iso X W),
    m (boundaryOps.comp u v) = m v ≫ m u)
  (s : ℝ) (hs : 0 < s)

include hc boundaryGeometry

theorem thermalKernel_of_injective (A : Obj)
    (hi : Function.Injective (m (X := A) (W := A))) : ThermalKernel partitionFunction Y m s A := by
  intro f hf
  have he : f = boundaryOps.ident A := hi (hf.trans (map_boundary_id boundaryGeometry Y m hc A).symm)
  rw [he, (boundaryAction).ident]

include symmetricLaws traceFolds hs

theorem thermalKernel_iff_trace_eq (A : Obj) :
    ThermalKernel partitionFunction Y m s A ↔
    ∀ ⦃W⦄ (u v : boundaryOps.Iso A W), m u = m v → ∀ ⦃X⦄ (f : bordisms.Hom X A) (g : bordisms.Hom W X),
      partitionFunction.ζ (bordisms.bordismTrace (bordisms.comp g (boundaryOps.post u f))) =
      partitionFunction.ζ (bordisms.bordismTrace (bordisms.comp g (boundaryOps.post v f))) := by
  constructor
  · intro h W u v he X f g
    have ha := (postArrow_eq_iff_trace partitionFunction symmetricLaws boundaryGeometry traceFolds u v s hs).mpr
      ((thermalKernel_iff_relative partitionFunction boundaryGeometry Y m hc s A).mp h u v he)
    have hh : (ketBoundaryIsos).postFamily partitionFunction u = (ketBoundaryIsos).postFamily partitionFunction v := congrArg Subtype.val ha
    have hk : bordisms.ket partitionFunction (boundaryOps.post u f) = bordisms.ket partitionFunction
      (boundaryOps.post v f) := by
      rw [← (ketBoundaryIsos).postFamily_ket, ← (ketBoundaryIsos).postFamily_ket, hh]
    have hu := congrArg (fun y => inner ℂ (bordisms.ket partitionFunction (bordisms.dag g)) y) hk
    simpa only [bordisms.overlap, tracePairing, bordisms.invol] using hu
  · intro h u he
    have hx := h u (boundaryOps.ident A) (he.trans (map_boundary_id boundaryGeometry Y m hc A).symm)
      (cylinders.cyl A (s/2)) (cylinders.cyl A (s/2))
    rw [(boundaryAction).ident, bordisms.cyclic, (boundaryAction).post_comp,
      ← cylinders.add A _ _ (half_pos hs) (half_pos hs), add_halves] at hx
    exact congrArg Complex.re hx

include hc in
theorem thermalKernel_length_iff (t : ℝ) (ht : 0 < t) (A : Obj) :
    ThermalKernel partitionFunction Y m s A ↔ ThermalKernel partitionFunction Y m t A :=
  (thermalKernel_iff_trace_eq partitionFunction symmetricLaws boundaryGeometry traceFolds Y m hc s hs A).trans
    (thermalKernel_iff_trace_eq partitionFunction symmetricLaws boundaryGeometry traceFolds Y m hc t ht A).symm

end Wormholes.TracePairingData
