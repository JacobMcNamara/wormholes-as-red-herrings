module

public import Wormholes.GermRegionFacing
public import Wormholes.GermRegionEtale

/-!
# Transporting a side across a map of regions

Test the side on a neighborhood of the compact region where the
chosen representative is defined. A change of coordinates carrying
one side to another transports the pullback condition.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open CategoryTheory Filter Set
open scoped Topology

universe v u

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]

section General

variable {admissibility : Rule X} {A B C : Region admissibility}

/-- The change of coordinates identifies the two sides as germs
along the source region. -/
def SideChange (f : A ⟶ B) (U : Set (X A.index)) (V : Set (X B.index)) : Prop :=
  ∀ p : Rep A B, mk p = f →
    ∀ᶠ x in 𝓝ˢ A.carrier, ∃ y, p.run x = some y ∧ (x ∈ U ↔ y ∈ V)

variable {f : A ⟶ B} {g : B ⟶ C} {U : Set (X A.index)}
  {V : Set (X B.index)} {W : Set (X C.index)}

theorem sideChange_mk (p : Rep A B)
    (h : ∀ᶠ x in 𝓝ˢ A.carrier, ∃ y, p.run x = some y ∧ (x ∈ U ↔ y ∈ V)) :
    SideChange (mk p) U V := by
  intro q eq
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  filter_upwards [mk_eq.mp eq x hx, eventually_nhdsSet_iff_forall.mp h x hx] with z hz hq
  rwa [hz]

theorem sideChange_id (A : Region admissibility) (U : Set (X A.index)) :
    SideChange (𝟙 A) U U :=
  sideChange_mk (Rep.ident A) (Eventually.of_forall fun x => ⟨x, rfl, Iff.rfl⟩)

theorem SideChange.compl (h : SideChange f U V) : SideChange f Uᶜ Vᶜ := by
  intro p hp
  filter_upwards [h p hp] with x hx
  obtain ⟨y, hy, e⟩ := hx
  exact ⟨y, hy, not_congr e⟩

theorem Rep.eventually_target (p : Rep A B) {Q : X B.index → Prop}
    (k : ∀ᶠ y in 𝓝ˢ B.carrier, Q y) :
    ∀ᶠ x in 𝓝ˢ A.carrier, ∃ y, p.run x = some y ∧ Q y := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  obtain ⟨a, ha, hb, hc⟩ := p.localMap x hx
  have ht := (admissibility.continuous hc.self_of_nhds).tendsto
  filter_upwards [ha, ht.eventually (eventually_nhdsSet_iff_forall.mp k _ hb)] with z he hq
  exact ⟨a z, he, hq⟩

/-- Properties valid near the target can be used at the same points as
the side equivalence. -/
theorem SideChange.eventually (h : SideChange f U V) (p : Rep A B) (hp : mk p = f)
    {Q : X B.index → Prop} (k : ∀ᶠ y in 𝓝ˢ B.carrier, Q y) :
    ∀ᶠ x in 𝓝ˢ A.carrier, ∃ y, p.run x = some y ∧ (x ∈ U ↔ y ∈ V) ∧ Q y := by
  filter_upwards [h p hp, p.eventually_target k] with x hx he
  obtain ⟨y, hy, e⟩ := hx
  obtain ⟨z, hz, hq⟩ := he
  have hh : z = y := Option.some.inj (hz.symm.trans hy)
  exact ⟨y, hy, e, hh ▸ hq⟩

theorem SideChange.comp (h : SideChange f U V) (k : SideChange g V W) :
    SideChange (f ≫ g) U W := by
  obtain ⟨p, rfl⟩ := presentation f
  obtain ⟨q, rfl⟩ := presentation g
  apply sideChange_mk (p.comp q)
  filter_upwards [h.eventually p rfl (k q rfl)] with x hx
  obtain ⟨y, hy, e, z, hz, d⟩ := hx
  refine ⟨z, ?_, e.trans d⟩
  change (p.run x).bind q.run = some z
  rw [hy]
  exact hz

theorem SideChange.pulls (h : SideChange f U V) (k : Pulls g V) :
    Pulls (f ≫ g) U := by
  obtain ⟨p, rfl⟩ := presentation f
  obtain ⟨q, rfl⟩ := presentation g
  intro a ha
  have eq : mk a = mk (p.comp q) := ha
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  filter_upwards [mk_eq.mp eq x hx,
    eventually_nhdsSet_iff_forall.mp (h.eventually p rfl (k q rfl)) x hx] with z he hz
  obtain ⟨y, hy, e, hq⟩ := hz
  have hh : a.hits z ↔ (p.comp q).hits z := by unfold Rep.hits; rw [he]
  exact hh.trans ((p.hits_comp q hy).trans (hq.trans e.symm))

theorem SideChange.inv (i : A ≅ B) (h : SideChange i.hom U V) :
    SideChange i.inv V U := by
  obtain ⟨p, hp⟩ := presentation i.hom
  intro q hq
  have eq : mk (q.comp p) = mk (Rep.ident B) := by
    rw [← mk_comp, hq, hp, i.inv_hom_id, mk_ident]
  have near : ∀ᶠ y in 𝓝ˢ B.carrier, (q.comp p).run y = some y :=
    eventually_nhdsSet_iff_forall.mpr (mk_eq.mp eq)
  filter_upwards [near, q.eventually_target (h p hp)] with y he hy
  obtain ⟨x, hx, z, hz, e⟩ := hy
  have ez : z = y := by
    change (q.run y).bind p.run = some y at he
    rw [hx] at he
    exact Option.some.inj (hz.symm.trans he)
  exact ⟨x, hx, ez ▸ e.symm⟩

end General

variable {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [∀ i, ChartedSpace ModelSpace (X i)] {A B : Region (Rule.etale smoothModel X)}
  {s : Sides A.carrier} {t : Sides B.carrier}

theorem SideChange.of_carries (p : Map A.carrier B.carrier) (hp : p.Smooth smoothModel smoothModel)
    (h : p.Carries s t) :
    SideChange (ofEtale (A := A) (B := B) p hp).hom s.futureᶜ t.futureᶜ := by
  apply sideChange_mk (Rep.ofMap p.partialHomeomorph p.maps hp.etale_forward)
  filter_upwards [eventually_nhdsSet_iff_forall.mpr h] with x hx
  exact ⟨p.partialHomeomorph x, rfl, not_congr hx.1⟩

end Wormholes.Spatial.Germ.Region
