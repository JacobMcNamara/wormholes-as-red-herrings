module

public import Wormholes.CylinderParameters

/-!
# Testing the first cylinder contraction at short times

The general cylinder identity is equivalent to the special case
of six equal positive parameters arbitrarily close to zero.
The proof uses neither an identity bordism nor cancellation for
gluing.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.BoundaryGeometry

open Filter
open scoped Topology

universe a u₀ v₀ w₀ r₀

variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {reflection : ReflectionData.{u₀,v₀,w₀} Closed Obj}
  {bordisms : TracePairingData.{u₀,v₀,w₀,r₀} reflection} {spatial : bordisms.SpatialData} {disjointUnion :
    bordisms.TensorData}
  {cylinders : bordisms.CylinderSemigroup} {kets : KetBordisms spatial disjointUnion cylinders}
    {boundaryOps : BoundaryOps kets}
  (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) {A B C X : Obj}

/-- Six equal positive parameters arbitrarily close to zero. -/
def Short (A : Obj) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ boundaryGeometry.contractCylinders A r r r = cylinders.cyl A (6*r)

theorem test_at_short (A : Obj) {r s t : ℝ} (hr : 0 < r) (hs : r < s) (ht : r + r < t)
    (h : boundaryGeometry.contractCylinders A r r r = cylinders.cyl A (6*r)) :
    boundaryGeometry.contractCylinders A s t t = cylinders.cyl A ((t+t) + ((s+s) + (t+t))) := by
  have h₁ : 0 < t := (add_pos hr hr).trans ht
  have h₂ : r+r < s-r+t := by linarith
  have hp : 0 < s-r+t-(r+r)+t := add_pos (sub_pos.mpr h₂) h₁
  have h₃ : 0 < 6*r := by positivity
  rw [boundaryGeometry.shorten hr hs h₁, boundaryGeometry.attach hr h₂ h₁, h, ← cylinders.add _ _ _ h₃ hp,
    ← cylinders.add _ _ _ hp (add_pos h₃ hp)]
  congr 1
  ring

theorem short_iff_test (A : Obj) : boundaryGeometry.Short A ↔
    (boundaryGeometry.leftContraction A).CylinderIdentity := by
  constructor
  · intro h s t hs ht
    obtain ⟨r,hr,hr',hh⟩ := h (min s (t/2)) (lt_min hs (half_pos ht))
    obtain ⟨hrs,hrt⟩ := lt_min_iff.mp hr'
    exact boundaryGeometry.test_at_short A hr hrs (by linarith) hh
  · intro h ε hε
    let r := ε/2
    have hr : 0 < r := half_pos hε
    refine ⟨r,hr,half_lt_self hε,?_⟩
    rw [show 6*r = r+r+((r+r)+(r+r)) by ring]
    exact h r r hr hr

end Wormholes.TracePairingData.BoundaryOps.BoundaryGeometry
