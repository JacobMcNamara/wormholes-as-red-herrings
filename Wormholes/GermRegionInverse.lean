module

public import Wormholes.GermRegionCategory
public import Wormholes.GermInverse
public import Mathlib.CategoryTheory.Iso

/-!
# Isomorphisms of nonempty regions

A representative on a nonempty region supplies a target point.
Extending it by this value outside its domain preserves the germ.
For an isomorphism, the two composites agree locally with the
identity, giving an open partial homeomorphism with admissible
germs in both directions.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open CategoryTheory Filter
open scoped Topology

universe v u

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B : Region admissibility}

theorem present_map (a : A ⟶ B) (hne : A.carrier.Nonempty) :
    ∃ f : X A.index → X B.index, ∃ (hf : Set.MapsTo f A.carrier B.carrier)
      (af : ∀ x ∈ A.carrier, ∀ᶠ y in 𝓝 x, admissibility.adm f y), mk (Rep.ofMap f hf af) = a := by
  obtain ⟨p,rfl⟩ := presentation a
  obtain ⟨x₀,h₀⟩ := hne
  obtain ⟨f₀,_,_,_⟩ := p.localMap x₀ h₀
  let f : X A.index → X B.index := fun x => (p.run x).getD (f₀ x₀)
  have he : ∀ x ∈ A.carrier, p.run =ᶠ[𝓝 x] (some ∘ f) := by
    intro x hx
    obtain ⟨g,hg,_,_⟩ := p.localMap x hx
    filter_upwards [hg] with y hy
    change p.run y = some ((p.run y).getD (f₀ x₀))
    rw [hy]
    rfl
  have hl : ∀ x ∈ A.carrier, f x ∈ B.carrier ∧ ∀ᶠ y in 𝓝 x, admissibility.adm f y := by
    intro x hx
    obtain ⟨g,eg,hg,ag⟩ := p.localMap x hx
    have hgf : g =ᶠ[𝓝 x] f := by
      filter_upwards [eg.symm.trans (he x hx)] with y hy
      exact Option.some.inj hy
    refine ⟨hgf.eq_of_nhds ▸ hg, ?_⟩
    filter_upwards [ag,hgf.eventually_nhds] with y hy ey
    exact admissibility.congr hy ey
  refine ⟨f,fun x hx => (hl x hx).1,fun x hx => (hl x hx).2,mk_eq.mpr ?_⟩
  exact fun x hx => (he x hx).symm

private theorem comp_id_germ {f : X A.index → X B.index} {g : X B.index → X A.index}
    {hf : Set.MapsTo f A.carrier B.carrier} {hg : Set.MapsTo g B.carrier A.carrier}
    {af : ∀ x ∈ A.carrier, ∀ᶠ y in 𝓝 x, admissibility.adm f y}
    {ag : ∀ y ∈ B.carrier, ∀ᶠ z in 𝓝 y, admissibility.adm g z}
    (h : mk (Rep.ofMap f hf af) ≫ mk (Rep.ofMap g hg ag) = 𝟙 A) :
    ∀ x ∈ A.carrier, (g ∘ f) =ᶠ[𝓝 x] id := by
  rw [mk_comp, ← mk_ident] at h
  intro x hx
  filter_upwards [mk_eq.mp h x hx] with y hy
  exact Option.some.inj hy

theorem present_iso (i : A ≅ B) (hne : A.carrier.Nonempty) :
    ∃ p : Map A.carrier B.carrier,
      ∃ (hf : ∀ x ∈ A.carrier, ∀ᶠ y in 𝓝 x, admissibility.adm (p.partialHomeomorph : X A.index → X B.index) y)
        (hg : ∀ x ∈ B.carrier, ∀ᶠ y in 𝓝 x, admissibility.adm (p.partialHomeomorph.symm : X B.index →
          X A.index) y),
        mk (Rep.ofMap _ p.maps hf) = i.hom ∧ mk (Rep.ofMap _ p.back hg) = i.inv := by
  obtain ⟨f,hf,af,ef⟩ := present_map i.hom hne
  obtain ⟨g,hg,ag,eg⟩ := present_map i.inv (hf.nonempty hne)
  have hl := i.hom_inv_id
  have hr := i.inv_hom_id
  rw [← ef,← eg] at hl hr
  have li := comp_id_germ hl
  have ri := comp_id_germ hr
  exact ⟨inverseMap f g hf hg
    (fun x hx => (af x hx).mono fun _ hy => admissibility.continuous hy)
    (fun y hy => (ag y hy).mono fun _ hz => admissibility.continuous hz) li ri,
    af,ag,ef,eg⟩

end Wormholes.Spatial.Germ.Region
