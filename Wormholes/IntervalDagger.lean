module

public import Wormholes.IntervalCompositionTransport
public import Wormholes.IntervalReflect
public import Wormholes.IntervalReversePairs

/-!
# Dagger on interval diagrams

Reflect the oriented edge weights and exchange incoming and outgoing
points. On a composite, the reflected seams are exactly the reversals
of the new seams. This preserves all circles, including those created
by gluing.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram

open SignModel
open scoped Classical

variable {α β γ α' β' : Type*}

def dag (f : IntervalBordism α β) : IntervalBordism β α :=
  f.reflect.transport (Signed.swap α β)

@[simp] theorem dag_gluingData (f : IntervalBordism α β) :
    f.dag.gluingData = f.gluingData.reflect.transport (Signed.swap α β) := rfl

private theorem swap_twice (α β : Type*) :
    Signed.comp (Signed.swap β α) (Signed.swap α β) = Signed.ident (α ⊕ β) := by
  apply Signed.ext
  · ext x
    cases x <;> rfl
  · funext x
    simp [Signed.swap]

@[simp] theorem dag_dag (f : IntervalBordism α β) : f.dag.dag = f := by
  rw [dag, dag, reflect_transport, reflect_reflect, ← transport_comp,
    swap_twice, transport_ident]

theorem dag_invol (f : IntervalBordism α β) : f.dag.dag = f := f.dag_dag

theorem dag_transport (f : IntervalBordism α β) (u : Signed α α') (v : Signed β β') :
    (f.transport (Signed.pair u v)).dag = f.dag.transport (Signed.pair v u) := by
  have he : Signed.comp (Signed.swap α' β') (Signed.pair u v) =
      Signed.comp (Signed.pair v u) (Signed.swap α β) := by
    apply Signed.ext
    · ext x
      cases x <;> rfl
    · funext x
      cases x <;> simp [Signed.pair, Signed.swap]
  rw [dag, dag, reflect_transport, ← transport_comp, ← transport_comp, he]

/-- Reverse both blocks of endpoints and then their order. -/
def dagSwap (α β γ : Type*) :
    Signed ((α ⊕ β) ⊕ (β ⊕ γ)) ((γ ⊕ β) ⊕ (β ⊕ α)) :=
  Signed.comp (Signed.swap (β ⊕ α) (γ ⊕ β))
    (Signed.pair (Signed.swap α β) (Signed.swap β γ))

theorem middle_dagSwap (α γ : Type*) (b : β) :
    ((middle α γ b).transport (dagSwap α β γ)).reflect = (middle γ α b).flip := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · change -((1 * 1) * (1 * 1) * 1 : ℤˣ) = -1
    simp

theorem joins_dagSwap (α β γ : Type*) [Finite β] :
    ((joins α β γ).image (fun s => s.transport (dagSwap α β γ))).image SignedEndpointPair.reflect =
      (joins γ β α).image SignedEndpointPair.flip := by
  simp only [joins, Finset.image_image, Function.comp_def, middle_dagSwap]

theorem sum_dagSwap (g : IntervalBordism β γ) (f : IntervalBordism α β) :
    ((f.gluingData.sum g.gluingData).transport (dagSwap α β γ)).reflect =
      g.dag.gluingData.sum f.dag.gluingData := by
  rw [IntervalGluingData.reflect_transport, IntervalGluingData.reflect_sum, dagSwap,
    IntervalGluingData.transport_comp,
    IntervalGluingData.transport_pair, IntervalGluingData.transport_swap, dag_gluingData, dag_gluingData]

/-- Dagger reverses composition for all complete matchings. -/
theorem dag_comp [Finite β] (g : IntervalBordism β γ) (f : IntervalBordism α β) :
    (comp g f).dag = comp f.dag g.dag := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.pad_injective (outer γ β α)
  dsimp only
  have he : ∀ z, (dagSwap α β γ).pointEquiv (outer α β γ z) =
      outer γ β α ((Signed.swap α γ).pointEquiv z) := by
    rintro (a | c) <;> rfl
  have hw : ∀ z, (dagSwap α β γ).weight (outer α β γ z) = (Signed.swap α γ).weight z := by
    rintro (a | c) <;> exact one_mul _
  have h : (f.gluingData.sum g.gluingData).Ready (joins α β γ) := joins_ready g f
  rw [dag_gluingData, ← (comp g f).gluingData.reflect.pad_transport (outer α β γ)
    (dagSwap α β γ) (Signed.swap α γ) (outer γ β α) he hw,
    ← IntervalGluingData.reflect_pad, comp_pad, comp_pad, ← IntervalGluingData.reflect_transport,
    IntervalGluingData.transport_glue _ _ _ h, IntervalGluingData.reflect_glue _ _ (h.transport (dagSwap α β γ)),
    joins_dagSwap, sum_dagSwap]
  exact IntervalGluingData.glue_flip _ _ (joins_ready f.dag g.dag)

end Wormholes.PinPair.IntervalDiagram
