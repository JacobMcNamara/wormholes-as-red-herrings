module

public import Wormholes.GermRegionImage

/-!
# Representatives near a nonempty compact region

Extend a partially defined representative to a function by choosing
an arbitrary value off its domain. Admissibility is asserted only
near the region.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open Filter
open scoped Topology

open Set CategoryTheory
universe u v
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B : Region admissibility}

theorem Rep.total (p : Rep A B) (hne : A.carrier.Nonempty) :
    ∃ f : X A.index → X B.index, MapsTo f A.carrier B.carrier ∧
      (∀ x ∈ A.carrier, ∀ᶠ y in 𝓝 x, admissibility.adm f y) ∧
      (∀ x ∈ A.carrier, p.run =ᶠ[𝓝 x] (some ∘ f)) := by
  obtain ⟨x,hx⟩ := hne
  let f := fun y => (p.run y).getD (p.point ⟨x,hx⟩).val
  have hh (z) (hz : z ∈ A.carrier) :
      ∀ᶠ y in 𝓝 z, admissibility.adm f y ∧ p.run y = some (f y) := by
    obtain ⟨g,e,_,hg⟩ := p.localMap z hz
    have eq : g =ᶠ[𝓝 z] f := by
      filter_upwards [e] with y hy
      dsimp only [f]
      rw [hy]
      rfl
    filter_upwards [hg,e,eq,eq.eventually_nhds] with y hy ey ky ly
    exact ⟨admissibility.congr hy ly,ey.trans (congrArg some ky)⟩
  refine ⟨f,?_,fun z hz => (hh z hz).mono fun _ h => h.1,
    fun z hz => (hh z hz).mono fun _ h => h.2⟩
  intro z hz
  have e := Option.some.inj ((hh z hz).self_of_nhds.2.symm.trans (p.run_point ⟨z,hz⟩))
  rw [e]
  exact (p.point ⟨z,hz⟩).property

end Wormholes.Spatial.Germ.Region
