module

public import Wormholes.GermDouble
public import Wormholes.GermGraphShrink

/-!
# Hausdorff neighborhoods in a two-chart gluing

Within the two chosen opens, the only possible failure of separation
comes from a limit pair of the graph that was not identified.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Double

open Filter
open scoped Topology

open Set Topology
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (e : OpenPartialHomeomorph X Y) {U : Set X} {V : Set Y}


def patch (U : Set X) (V : Set Y) : Set (Double e) := left e '' U ∪ right e '' V

theorem patch_open (hU : IsOpen U) (hV : IsOpen V) : IsOpen (patch e U V) :=
  ((left_open e).isOpenMap _ hU).union ((right_open e).isOpenMap _ hV)

def GraphClosed (U : Set X) (V : Set Y) : Prop :=
  ∀ z ∈ closure {p : X × Y | p.1 ∈ e.source ∧ e p.1 = p.2},
    z ∈ U ×ˢ V → z.1 ∈ e.source ∧ e z.1 = z.2

private theorem separate_one {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    [T2Space A] {f : A → Z} (hf : IsOpenEmbedding f) {x y : A} (ne : f x ≠ f y) :
    ∃ u v : Set Z, IsOpen u ∧ IsOpen v ∧ f x ∈ u ∧ f y ∈ v ∧ Disjoint u v := by
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation (fun h : x = y => ne (congrArg f h))
  refine ⟨f '' u, f '' v, hf.isOpenMap _ hu, hf.isOpenMap _ hv,
    mem_image_of_mem _ hx, mem_image_of_mem _ hy, disjoint_left.mpr ?_⟩
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  exact disjoint_left.mp hd hz (hf.injective he ▸ hw)

theorem separate_two (h : GraphClosed e U V) {x : X} {y : Y} (hx : x ∈ U) (hy : y ∈ V)
    (ne : left e x ≠ right e y) :
    ∃ u v : Set (Double e), IsOpen u ∧ IsOpen v ∧ left e x ∈ u ∧ right e y ∈ v ∧ Disjoint u v := by
  let graphSet := {p : X × Y | p.1 ∈ e.source ∧ e p.1 = p.2}
  have hz : (x,y) ∈ (closure graphSet)ᶜ := fun hh => ne ((left_eq_right e).mpr (h _ hh ⟨hx,hy⟩))
  obtain ⟨u,v,hu,hx',hv,hy',hd⟩ :=
    mem_nhds_prod_iff'.mp (isClosed_closure.isOpen_compl.mem_nhds hz)
  refine ⟨left e '' u, right e '' v, (left_open e).isOpenMap _ hu,
    (right_open e).isOpenMap _ hv, mem_image_of_mem _ hx', mem_image_of_mem _ hy',
    disjoint_left.mpr ?_⟩
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  exact hd (show (z,w) ∈ u ×ˢ v from ⟨hz,hw⟩) (subset_closure ((left_eq_right e).mp he.symm))

theorem separate [T2Space X] [T2Space Y] (h : GraphClosed e U V)
    {x y : Double e} (hx : x ∈ patch e U V) (hy : y ∈ patch e U V) (ne : x ≠ y) :
    ∃ u v : Set (Double e), IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v := by
  rcases hx with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ <;> rcases hy with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
  · exact separate_one (left_open e) ne
  · exact separate_two e h hx hy ne
  · obtain ⟨v,u,hv,hu,hv',hu',hd⟩ := separate_two e h hy hx ne.symm
    exact ⟨u,v,hu,hv,hu',hv',hd.symm⟩
  · exact separate_one (right_open e) ne

theorem t2_patch [T2Space X] [T2Space Y] (h : GraphClosed e U V) : T2Space (patch e U V) where
  t2 := by
    intro x y ne
    obtain ⟨u,v,hu,hv,hx,hy,hd⟩ :=
      separate e h x.property y.property (fun eq => ne (Subtype.ext eq))
    exact ⟨_,_,hu.preimage continuous_subtype_val,hv.preimage continuous_subtype_val,hx,hy,
      hd.preimage Subtype.val⟩

end Wormholes.Spatial.Germ.Double
