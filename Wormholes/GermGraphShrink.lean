module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Separation.Regular

/-!
# Shrinking a gluing graph around a compact gluing locus

The graph over a small open neighborhood of the gluing locus can acquire limit
points over the boundary of that neighborhood. The intersection condition keeps
these extra pairs away from the product of the two compact regions.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ

open Set Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [T2Space Y]

theorem shrink_graph (e : OpenPartialHomeomorph X Y) {K S : Set X} {L : Set Y}
    (hK : IsCompact K) (hL : IsCompact L) (hS : IsCompact S) (he : S ⊆ e.source)
    (h : ∀ᶠ x in 𝓝ˢ S, x ∈ K → e x ∈ L → x ∈ S) :
    ∃ (W U : Set X) (V : Set Y), IsOpen W ∧ IsOpen U ∧ IsOpen V ∧
      S ⊆ W ∧ W ⊆ e.source ∧ K ⊆ U ∧ L ⊆ V ∧
      (∀ x ∈ W, x ∈ K → e x ∈ L → x ∈ S) ∧
      (∀ z ∈ closure {p : X × Y | p.1 ∈ W ∧ e p.1 = p.2},
        z ∈ U ×ˢ V → z.1 ∈ W ∧ e z.1 = z.2) := by
  obtain ⟨W, hW, hSW, hw⟩ := hS.exists_isOpen_closure_subset
    (inter_mem (e.open_source.mem_nhdsSet.mpr he) h)
  have hc : ContinuousOn e (closure W) := e.continuousOn.mono (hw.trans inter_subset_left)
  let graphSet := {p : X × Y | p.1 ∈ W ∧ e p.1 = p.2}
  have hG : closure graphSet ⊆ {p : X × Y | p.1 ∈ closure W ∧ e p.1 = p.2} := by
    have hf : IsClosed ((Prod.fst : X × Y → X) ⁻¹' closure W) :=
      isClosed_closure.preimage continuous_fst
    exact closure_minimal (fun _ hz => ⟨subset_closure hz.1, hz.2⟩)
      (hf.isClosed_eq (hc.comp continuous_fst.continuousOn (fun _ hx => hx)) continuous_snd.continuousOn)
  let bad := closure graphSet ∩ (Prod.fst ⁻¹' Wᶜ)
  have hbad : IsClosed bad := isClosed_closure.inter (hW.isClosed_compl.preimage continuous_fst)
  have hKL : K ×ˢ L ⊆ badᶜ := by
    intro z hz hb
    obtain ⟨hz', heq⟩ := hG hb.1
    exact hb.2 (hSW ((hw hz').2 hz.1 (heq.symm ▸ hz.2)))
  obtain ⟨U, V, hU, hV, hKU, hLV, hUV⟩ :=
    generalized_tube_lemma hK hL hbad.isOpen_compl hKL
  refine ⟨W, U, V, hW, hU, hV, hSW, fun _ hx => (hw (subset_closure hx)).1,
    hKU, hLV, fun _ hx => (hw (subset_closure hx)).2, ?_⟩
  intro z hz hzUV
  exact ⟨Classical.byContradiction fun hn => hUV hzUV ⟨hz, hn⟩, (hG hz).2⟩

end Wormholes.Spatial.Germ
