module

public import Wormholes.IntervalDaggerTensor
public import Wormholes.IntervalPointTraces

/-!
# Transport along a relabeled unit cylinder
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
theorem post_ident (f : IntervalBordism α β) : post (Signed.ident β) f = f := by
  rw [post, Signed.pair_ident, transport_ident]

theorem post_comp [Finite β] (u : Signed γ δ) (g : IntervalBordism β γ) (f : IntervalBordism α β) :
    comp (post u g) f = post u (comp g f) := by
  unfold post
  rw [transport_compose g f _ (Signed.ident β) _, Signed.pair_ident, transport_ident]

theorem comp_post_ident [Finite α] [Finite β] (u : Signed α β) (g : IntervalBordism β γ) :
    comp g (post u (ident α)) =
      g.transport (Signed.pair (Signed.inv u) (Signed.ident γ)) := by
  have h := transport_compose g (ident β) (Signed.inv u) (Signed.ident β) (Signed.ident γ)
  rw [comp_ident, Signed.pair_ident, transport_ident] at h
  have he : post u (ident α) =
      (ident β).transport (Signed.pair (Signed.inv u) (Signed.ident β)) := by
    rw [← ident_transport u, ← transport_comp, ← Signed.pair_comp,
      Signed.inv_comp, Signed.ident_comp]
    rfl
  rw [he, h]

theorem post_post (v : Signed γ δ) (u : Signed β γ) (f : IntervalBordism α β) :
    post v (post u f) = post (Signed.comp v u) f := by
  rw [post,post,post,← transport_comp,← Signed.pair_comp,Signed.ident_comp]

end IntervalDiagram

end Wormholes.PinPair
