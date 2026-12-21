module

public import Wormholes.SourceTranslationGerm
public import Wormholes.SourceCylinders

/-!
# Cylinders depend only on the germ of the time translations

Equality in `SameGerms` means agreement of the translations for
times near zero in the sense of SourceTranslationGerm. The short
cylinders then have the same 𝓧-isomorphism class relative to the boundary, component
by component. Subdivision proves equality for every positive time.
Thus a change of representative leaves the cylinders of (3.22)
unchanged. Different choices of time symmetry need not agree.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep GermRep.Bordism Outward Filter
open scoped Topology

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
  {boundaryModel : Set ModelSpace}

namespace GermRep.Pieces

variable {ι : Type w} {F F' : ι → sources.GermRep} (q : Pieces F) (r : Pieces F')
  (f : ∀ i, (germs sources).obj (F i) ≅ (germs sources).obj (F' i))

def mapIso : (germs sources).obj q.apex ≅ (germs sources).obj r.apex where
  hom := q.map r (fun i => (f i).hom)
  inv := r.map q (fun i => (f i).inv)
  hom_inv_id := by
    apply q.ext
    intro i
    rw [q.leg_map_assoc,r.leg_map,Iso.hom_inv_id_assoc,Category.comp_id]
  inv_hom_id := by
    apply r.ext
    intro i
    rw [r.leg_map_assoc,q.leg_map,Iso.inv_hom_id_assoc,Category.comp_id]

theorem leg_mapIso (i : ι) :
    q.leg i ≫ (q.mapIso r f).hom = (f i).hom ≫ r.leg i :=
  q.leg_map r (fun i => (f i).hom) i

end GermRep.Pieces

namespace UnitaryStructure.Translations

variable {unitaryStructure : UnitaryStructure.{u,v,h,v',u',w} sources boundaryModel}
  {translations₁ translations₂ : unitaryStructure.Translations}
local notation "germOf" => Functor.obj (germs sources)

/-- The germs of the time translations agree on each connected
spatial manifold. The charts and the sizes of the intervals can differ. -/
def SameGerms (translations₁ translations₂ : unitaryStructure.Translations) : Prop :=
  ∀ i, (translations₁.localAction i).translationGerm = (translations₂.localAction i).translationGerm

theorem SameGerms.short (he : translations₁.SameGerms translations₂) (B : unitaryStructure.Boundaries) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (h : translations₁.Short B t) (k : translations₂.Short B t),
      shortArrow h = shortArrow k := by
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : B.Index,
      ∀ (h : (translations₁.localAction (B.piece i)).action.Short t)
        (k : (translations₂.localAction (B.piece i)).action.Short t),
      ∃ f : germOf (Slice.TranslationCollar.shortCylinder h).region ≅ germOf
        (Slice.TranslationCollar.shortCylinder k).region,
        (Slice.TranslationCollar.shortCylinder h).incomingMap ≫ f.hom =
          (Slice.TranslationCollar.shortCylinder k).incomingMap ∧
        (Slice.TranslationCollar.shortCylinder h).outgoingMap ≫ f.hom =
          (Slice.TranslationCollar.shortCylinder k).outgoingMap :=
    eventually_all.mpr fun i => Slice.TranslationCollar.compare_shortCylinder (he (B.piece i))
  filter_upwards [small] with t ht
  intro h k
  let l := shortCylinders h
  let r := shortCylinders k
  choose f hf hg using fun i => ht i (h i) (k i)
  apply (l.rep unitaryStructure.reverses).iso (r.rep unitaryStructure.reverses) (l.parts.mapIso r.parts f)
  · funext i
    change ((l.part i).incomingMap ≫ l.parts.leg i) ≫ _ = (r.part i).incomingMap ≫ r.parts.leg i
    erw [Category.assoc,Pieces.leg_mapIso,← Category.assoc,hf i]
    rfl
  · funext i
    change ((l.part i).outgoingMap ≫ l.parts.leg i) ≫ _ = (r.part i).outgoingMap ≫ r.parts.leg i
    erw [Category.assoc,Pieces.leg_mapIso,← Category.assoc,hg i]
    rfl

variable [LocallyCompactSpace ModelSpace]

theorem SameGerms.atTime (he : translations₁.SameGerms translations₂) (B : unitaryStructure.Boundaries)
    (t : ℝ) (ht : 0 < t) :
    translations₁.atTime B t ht = translations₂.atTime B t ht := by
  let P (s : ℝ) := ∀ h : 0 < s, translations₁.atTime B s h = translations₂.atTime B s h
  refine induction_half P ?_ ?_ t ht ht
  · filter_upwards [translations₁.small B,translations₂.small B,he.short B] with s h k e
    intro p
    rw [translations₁.atTime_short p h,translations₂.atTime_short p k,e h k]
  · intro s hs ih p
    rw [translations₁.halves B p,translations₂.halves B p,ih (half_pos hs)]

omit [LocallyCompactSpace ModelSpace] in
private theorem cylinder_ext {unitaryBordisms : UnitaryBordism
    (outgoingRegions.{u,v,h,v',u',_,_,w} unitaryStructure.forgetHermitian).restriction unitaryStructure.data}
    {cylinders₁ cylinders₂ : unitaryBordisms.Cylinders}
    (h : ∀ B t ht, cylinders₁.atTime B t ht = cylinders₂.atTime B t ht) : cylinders₁ = cylinders₂ := by
  rcases cylinders₁ with ⟨⟨f,_⟩,_⟩
  rcases cylinders₂ with ⟨⟨g,_⟩,_⟩
  have e : f = g := funext fun B => funext fun t => funext (h B t)
  subst g
  rfl

/-- The whole family of positive cylinders factors through the
translation germs. -/
theorem SameGerms.cylinders (he : translations₁.SameGerms translations₂) : translations₁.cylinders =
    translations₂.cylinders :=
  cylinder_ext (unitaryStructure := unitaryStructure) he.atTime

end UnitaryStructure.Translations
end Wormholes.Source.SmoothStack
