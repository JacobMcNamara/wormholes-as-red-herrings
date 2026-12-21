module

public import Wormholes.GermBundleRegion
public import Wormholes.GermLocalMap

/-!
# Maps of the bundles over germs with 𝓧-structure

Over a fixed germ with 𝓧-structure, a morphism of regions with bundles is determined by
its continuous equivariant map on the total spaces. The base germ is kept
as separate data throughout, since its point map alone need not determine
the germ.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open CategoryTheory

universe u v w t
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
  {G : Type t} [Group G] {A B C : RegionWithBundle action G}

def mapTotal (f : A ⟶ B) : A.bundle.Total → B.bundle.Total :=
  LocalSystem.mapTotal A.bundle B.bundle (Region.point f.down.val) f.gauge

@[simp] theorem mapTotal_base (f : A ⟶ B) (p : A.bundle.Total) :
    (mapTotal f p).base = Region.point f.down.val p.base := rfl

@[simp] theorem mapTotal_coord (f : A ⟶ B) (p : A.bundle.Total) :
    (mapTotal f p).coord = f.gauge p.base * p.coord := rfl

theorem mapTotal_equivariant (f : A ⟶ B) (p : A.bundle.Total) (g : G) :
    mapTotal f ⟨p.base, p.coord * g⟩ = ⟨(mapTotal f p).base, (mapTotal f p).coord * g⟩ :=
  LocalSystem.mapTotal_equivariant _ _ _ _ p g

theorem continuous_mapTotal (f : A ⟶ B) : Continuous (mapTotal f) :=
  (LocalSystem.continuous_mapTotal_iff _ _ (Region.point_continuous f.down.val) _).mpr f.valid

@[simp] theorem mapTotal_id (A : RegionWithBundle action G) : mapTotal (𝟙 A) = id := by
  funext p
  apply LocalSystem.Total.ext <;> simp

@[simp] theorem mapTotal_comp (f : A ⟶ B) (g : B ⟶ C) :
    mapTotal (f ≫ g) = mapTotal g ∘ mapTotal f := by
  funext p
  apply LocalSystem.Total.ext <;> simp [mul_assoc]

theorem mapTotal_ext {f g : A ⟶ B} (hd : f.down = g.down) (h : mapTotal f = mapTotal g) :
    f = g := by
  apply hom_ext hd
  intro x
  simpa only [mapTotal_coord, mul_one] using
    congrArg LocalSystem.Total.coord (congrFun h ⟨x, 1⟩)

theorem mapTotal_eq_iff {f g : A ⟶ B} (hd : f.down = g.down) :
    mapTotal f = mapTotal g ↔ f = g :=
  ⟨mapTotal_ext hd, fun h => congrArg mapTotal h⟩

theorem existsUnique_mapTotal (d : A.base ⟶ B.base) (φ : A.bundle.Total → B.bundle.Total)
    (hc : Continuous φ) (hb : ∀ p, (φ p).base = Region.point d.val p.base)
    (he : ∀ (p : A.bundle.Total) (g : G), φ ⟨p.base, p.coord * g⟩ = ⟨(φ p).base, (φ p).coord * g⟩) :
    ∃! f : A ⟶ B, f.down = d ∧ mapTotal f = φ := by
  obtain ⟨a, ⟨ha, h⟩, _⟩ := LocalSystem.existsUnique_mapTotal A.bundle B.bundle φ hc hb he
  exact ⟨⟨d, a, ha⟩, ⟨rfl, h⟩, fun f hf => mapTotal_ext hf.1 (hf.2.trans h.symm)⟩

def totalHomeomorph (i : A ≅ B) : A.bundle.Total ≃ₜ B.bundle.Total where
  toFun := mapTotal i.hom
  invFun := mapTotal i.inv
  left_inv p := by
    change (mapTotal i.inv ∘ mapTotal i.hom) p = p
    rw [← mapTotal_comp, i.hom_inv_id, mapTotal_id, id_eq]
  right_inv p := by
    change (mapTotal i.hom ∘ mapTotal i.inv) p = p
    rw [← mapTotal_comp, i.inv_hom_id, mapTotal_id, id_eq]
  continuous_toFun := continuous_mapTotal _
  continuous_invFun := continuous_mapTotal _

@[simp] theorem totalHomeomorph_apply (i : A ≅ B) (p : A.bundle.Total) :
    totalHomeomorph i p = mapTotal i.hom p := rfl

@[simp] theorem totalHomeomorph_symm_apply (i : A ≅ B) (p : B.bundle.Total) :
    (totalHomeomorph i).symm p = mapTotal i.inv p := rfl

theorem totalHomeomorph_equivariant (i : A ≅ B) (p : A.bundle.Total) (g : G) :
    totalHomeomorph i ⟨p.base, p.coord * g⟩ =
      ⟨(totalHomeomorph i p).base, (totalHomeomorph i p).coord * g⟩ :=
  mapTotal_equivariant i.hom p g

/-- An equivariant homeomorphism over an 𝓧-isomorphism lifts uniquely.
The inverse is forced by the inverse homeomorphism. -/
theorem existsUnique_totalHomeomorph (d : A.base ≅ B.base) (φ : A.bundle.Total ≃ₜ B.bundle.Total)
    (hb : ∀ p, (φ p).base = Region.point d.hom.val p.base)
    (he : ∀ (p : A.bundle.Total) (g : G), φ ⟨p.base, p.coord * g⟩ = ⟨(φ p).base, (φ p).coord * g⟩) :
    ∃! i : A ≅ B, i.hom.down = d.hom ∧ totalHomeomorph i = φ := by
  have hb' : ∀ p, (φ.symm p).base = Region.point d.inv.val p.base := by
    intro p
    have h := hb (φ.symm p)
    rw [φ.apply_symm_apply] at h
    rw [h, ← Region.point_comp, ← StructuredRegion.comp_val, d.hom_inv_id, StructuredRegion.id_val,
      Region.point_id]
  have he' : ∀ (p : B.bundle.Total) (g : G),
      φ.symm ⟨p.base, p.coord * g⟩ = ⟨(φ.symm p).base, (φ.symm p).coord * g⟩ := by
    intro p g
    apply φ.injective
    rw [φ.apply_symm_apply, he, φ.apply_symm_apply]
  obtain ⟨f, ⟨df, hf⟩, _⟩ := existsUnique_mapTotal d.hom φ φ.continuous hb he
  obtain ⟨g, ⟨dg, hg⟩, _⟩ := existsUnique_mapTotal d.inv φ.symm φ.symm.continuous hb' he'
  have hfg : f ≫ g = 𝟙 A := by
    apply mapTotal_ext
    · rw [comp_down, df, dg, d.hom_inv_id, id_down]
    · rw [mapTotal_comp, hf, hg, mapTotal_id]
      exact funext φ.symm_apply_apply
  have hgf : g ≫ f = 𝟙 B := by
    apply mapTotal_ext
    · rw [comp_down, dg, df, d.inv_hom_id, id_down]
    · rw [mapTotal_comp, hg, hf, mapTotal_id]
      exact funext φ.apply_symm_apply
  let i : A ≅ B := ⟨f, g, hfg, hgf⟩
  refine ⟨i, ⟨df, Homeomorph.ext (congrFun hf)⟩, ?_⟩
  intro j hj
  apply Iso.ext
  apply mapTotal_ext (hj.1.trans df.symm)
  exact (congrArg (fun e : A.bundle.Total ≃ₜ B.bundle.Total => e.toFun) hj.2).trans hf.symm

end Wormholes.Spatial.Germ.RegionWithBundle
