module

public import Wormholes.GermRegionImage
public import Wormholes.GermRegionFacing

/-!
# Transporting the surviving boundary along an inclusion

An exterior point keeps the old membership predicate on a full
neighborhood of that point. A boundary identification disjoint from the gluing locus
therefore keeps its side condition.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}


def direct (f : A ⟶ B) (s : Set (X A.index)) : Set (X B.index) :=
  (fun x : A.carrier => (point f x).val) '' (Subtype.val ⁻¹' s)

theorem image_comp_direct (f : A ⟶ B) (g : B ⟶ C) :
    image (f ≫ g) = direct g (image f) := image_comp f g

theorem direct_union (f : A ⟶ B) (s t : Set (X A.index)) :
    direct f (s ∪ t) = direct f s ∪ direct f t := by
  unfold direct
  rw [preimage_union,image_union]

theorem direct_iUnion (f : A ⟶ B) {ι : Type*} (s : ι → Set (X A.index)) :
    direct f (⋃ i, s i) = ⋃ i, direct f (s i) := by
  unfold direct
  rw [preimage_iUnion,image_iUnion]

theorem direct_sub (f : A ⟶ B) (s : Set (X A.index)) : direct f s ⊆ image f :=
  image_subset_range _ _

theorem direct_mono (f : A ⟶ B) {s t : Set (X A.index)} (h : s ⊆ t) :
    direct f s ⊆ direct f t := image_mono (preimage_mono h)

theorem direct_disjoint {f : A ⟶ B} (hf : Function.Injective (point f))
    {s t : Set (X A.index)} (h : Disjoint s t) : Disjoint (direct f s) (direct f t) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  obtain rfl := hf (Subtype.ext he : point f y = point f x)
  exact disjoint_left.mp h hx hy

theorem direct_eq_image (f : A ⟶ B) {s : Set (X A.index)} (hs : s ⊆ A.carrier)
    (l : X A.index → X B.index) (hl : ∀ x : A.carrier, (point f x).val = l x.val) :
    direct f s = l '' s := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,(hl x).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hs hx⟩,hx,hl _⟩

def Exterior (f : A ⟶ B) (s : Set (X A.index)) : Prop :=
  ∀ p : Rep A B, mk p = f → ∀ x ∈ A.carrier \ s, ∀ᶠ y in 𝓝 x, p.hits y ↔ y ∈ A.carrier

theorem exterior_mk (p : Rep A B) (s : Set (X A.index))
    (h : ∀ x ∈ A.carrier \ s, ∀ᶠ y in 𝓝 x, p.hits y ↔ y ∈ A.carrier) :
    Exterior (mk p) s := by
  intro q e x hx
  filter_upwards [mk_eq.mp e x hx.1,h x hx] with y hy he
  unfold Rep.hits
  rw [hy]
  exact he

theorem Pulls.exterior {f : D ⟶ A} {g : A ⟶ B} {U : Set (X D.index)} {s : Set (X A.index)}
    (hf : Pulls f U) (hg : Exterior g s) (hd : Disjoint (image f) s) :
    Pulls (f ≫ g) U := by
  obtain ⟨p,rfl⟩ := presentation f
  obtain ⟨q,rfl⟩ := presentation g
  intro r hr
  rw [mk_comp] at hr
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  obtain ⟨a,ea,ha,aa⟩ := p.localMap x hx
  have hn : a x ∉ s := disjoint_left.mp hd
    ⟨⟨x,hx⟩,Option.some.inj ((point_mk p ⟨x,hx⟩).symm.trans ea.self_of_nhds)⟩
  filter_upwards [mk_eq.mp hr x hx,ea,
    (admissibility.continuous aa.self_of_nhds).tendsto.eventually (hg q rfl (a x) ⟨ha,hn⟩),
    eventually_nhdsSet_iff_forall.mp (hf p rfl) x hx] with y he hy hq hp
  have hr' : r.hits y ↔ (p.comp q).hits y := by unfold Rep.hits; rw [he]
  exact hr'.trans ((p.hits_comp q hy).trans (hq.trans ((p.hits_of_eq hy).symm.trans hp)))

end Wormholes.Spatial.Germ.Region
