module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# Pasting compatible germs along two compact sets

Agreement near each point of the intersection yields open neighborhoods
of the two sets whose overlap lies in the agreement locus. A piecewise
choice there gives a single representative of both prescribed germs.
The target needs no topology.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Set Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] {S T : Set X}

theorem paste_open (hs : IsCompact S) (ht : IsCompact T) (f g : X → Y)
    (he : ∀ x ∈ S ∩ T, f =ᶠ[𝓝 x] g) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ S ⊆ U ∧ T ⊆ V ∧ EqOn f g (U ∩ V) := by
  have h : {x | f x = g x} ∈ 𝓝ˢ (S ∩ T) := mem_nhdsSet_iff_forall.mpr he
  rw [hs.nhdsSet_inter_eq ht] at h
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := mem_inf_iff_superset.mp h
  obtain ⟨U,hu,hsu,hup⟩ := mem_nhdsSet_iff_exists.mp hP
  obtain ⟨V,hv,htv,hvq⟩ := mem_nhdsSet_iff_exists.mp hQ
  exact ⟨U,V,hu,hv,hsu,htv,fun _ hx => hPQ ⟨hup hx.1,hvq hx.2⟩⟩

theorem paste (hs : IsCompact S) (ht : IsCompact T) (f g : X → Y)
    (he : ∀ x ∈ S ∩ T, f =ᶠ[𝓝 x] g) :
    ∃ k : X → Y, (∀ x ∈ S, k =ᶠ[𝓝 x] f) ∧ (∀ x ∈ T, k =ᶠ[𝓝 x] g) := by
  classical
  obtain ⟨U,V,hu,hv,hsu,htv,hfg⟩ := paste_open hs ht f g he
  refine ⟨U.piecewise f g, ?_, ?_⟩
  · intro x hx
    filter_upwards [hu.mem_nhds (hsu hx)] with y hy
    exact piecewise_eq_of_mem U f g hy
  · intro x hx
    filter_upwards [hv.mem_nhds (htv hx)] with y hy
    by_cases h : y ∈ U
    · exact (piecewise_eq_of_mem U f g h).trans (hfg ⟨h,hy⟩)
    · exact piecewise_eq_of_notMem U f g h

end Wormholes.Spatial.Germ
