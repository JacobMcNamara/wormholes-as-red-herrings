module

public import Wormholes.SmoothClosedFunctor

/-!
# One newly closed component with all previous multiplicities retained
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPair

namespace Inventory
variable {α β : Type*} [Finite α] [Finite β]

theorem tally_option (v : Option α → ℤˣ) :
    tally v = tally (v ∘ some) * Circles.single (v none) := by
  let := Fintype.ofFinite α
  rw [mul_comm,tally,tally,finite_univ (Option α),finite_univ α]
  change Multiplicative.ofAdd ((none ::ₘ (Finset.univ : Finset α).val.map some).map v) = _
  rw [Multiset.map_cons,Multiset.map_map]
  rfl

theorem tally_extra (e : Option α ≃ β) (s : α → ℤˣ) (t : β → ℤˣ) (z : ℤˣ)
    (hs : ∀ i, t (e (some i)) = s i) (hz : t (e none) = z) :
    tally t = tally s * Circles.single z := by
  rw [tally_equiv e (t ∘ e) t (fun _ => rfl),tally_option]
  rw [show (t ∘ e) ∘ some = s from funext hs,show (t ∘ e) none = z from hz]

end Inventory

end Wormholes.SmoothOne
