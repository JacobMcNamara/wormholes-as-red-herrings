module

public import Wormholes.GermRegionExterior

/-!
# Restricting the two ends to separate pieces

A cut away from an end leaves the preimage of the region unchanged near
that end. Along the overlap of the pieces the two inclusions satisfy
the same covering and intersection tests as a pair of boundary identifications.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}
  {i : I} {s t u : Set (X i)} {hs : IsCompact s} {ht : IsCompact t}
  {hu : IsCompact u}

theorem hits_exterior {v : Set (X A.index)} (p : Rep D A) (q : Rep A C)
    (he : Exterior (mk q) v) (hd : Disjoint (image (mk p)) v) :
    ∀ᶠ x in 𝓝ˢ D.carrier, (p.comp q).hits x ↔ p.hits x := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  obtain ⟨a,ea,ha,aa⟩ := p.localMap x hx
  have hn : a x ∉ v := disjoint_left.mp hd
    ⟨⟨x,hx⟩,Option.some.inj ((point_mk p ⟨x,hx⟩).symm.trans ea.self_of_nhds)⟩
  filter_upwards [ea,(admissibility.continuous aa.self_of_nhds).tendsto.eventually
    (he q rfl (a x) ⟨ha,hn⟩)] with y hy hq
  exact (p.hits_comp q hy).trans (hq.trans (p.hits_of_eq hy).symm)

theorem Facing.of_exterior {f : D ⟶ A} {g : D ⟶ B} {l : A ⟶ C} {r : B ⟶ C}
    {v : Set (X A.index)} {w : Set (X B.index)} (h : Facing (f ≫ l) (g ≫ r))
    (hl : Exterior l v) (hr : Exterior r w)
    (hd : Disjoint (image f) v) (he : Disjoint (image g) w) : Facing f g := by
  obtain ⟨p,rfl⟩ := presentation f
  obtain ⟨q,rfl⟩ := presentation g
  obtain ⟨a,rfl⟩ := presentation l
  obtain ⟨b,rfl⟩ := presentation r
  apply facing_mk
  filter_upwards [h (p.comp a) (q.comp b) rfl rfl,
    hits_exterior p a hl hd,hits_exterior q b hr he] with x hx ha hb
  rwa [ha,hb] at hx

theorem exterior_incl [T2Space (X i)] (h : s ⊆ u) (k : IsCompact t) (e : s ∪ t = u) :
    Exterior (incl (admissibility := admissibility) (hs := hs) (ht := hu) h) t := by
  apply exterior_mk
  intro x hx
  filter_upwards [k.isClosed.isOpen_compl.mem_nhds hx.2] with y hy
  change (∃ z ∈ u, some y = some z) ↔ y ∈ s
  constructor
  · rintro ⟨z,hz,he⟩
    have hw : y ∈ s ∪ t := e.symm ▸ (Option.some.inj he).symm ▸ hz
    exact hw.resolve_right hy
  · exact fun a => ⟨y,h a,rfl⟩

theorem facing_inter (hc : IsCompact (s ∩ t))
    (h : ∀ᶠ x in 𝓝ˢ (s ∩ t), x ∈ s ∪ t) :
    Facing (incl (admissibility := admissibility) (hs := hc) (ht := hs) inter_subset_left)
      (incl (ht := ht) inter_subset_right) := by
  apply facing_mk
  filter_upwards [h] with x hx
  change ((∃ y ∈ s, some x = some y) ∨ (∃ y ∈ t, some x = some y)) ∧
    ((∃ y ∈ s, some x = some y) → (∃ y ∈ t, some x = some y) → x ∈ s ∩ t)
  constructor
  · exact hx.imp (fun h => ⟨x,h,rfl⟩) (fun h => ⟨x,h,rfl⟩)
  · rintro ⟨y,hy,ey⟩ ⟨z,hz,ez⟩
    exact ⟨(Option.some.inj ey).symm ▸ hy,(Option.some.inj ez).symm ▸ hz⟩

theorem image_incl (h : s ⊆ t) : image (incl (admissibility := admissibility) (hs := hs) (ht := ht) h) = s := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact (congrArg (fun z => z ∈ s) (point_incl (admissibility := admissibility) (hs := hs) (ht := ht) h x)).mpr
      x.property
  · intro y hy
    exact ⟨⟨y,hy⟩,point_incl h _⟩

theorem injective_incl (h : s ⊆ t) :
    Function.Injective (point (incl (admissibility := admissibility) (hs := hs) (ht := ht) h)) := by
  intro x y e
  have hxy := congrArg Subtype.val e
  have ep := point_incl (admissibility := admissibility) (hs := hs) (ht := ht) h
  exact Subtype.ext ((ep x).symm.trans (hxy.trans (ep y)))

end Wormholes.Spatial.Germ.Region
