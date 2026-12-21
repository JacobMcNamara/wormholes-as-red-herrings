module

public import Wormholes.SourcePieces
public import Wormholes.SourceGermBar

/-!
# Comparing finite coproducts and transporting them by conjugation
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {S X Y T W D B : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

open Set
universe w
variable {ι κ : Type w} {F : ι → sources.GermRep}

namespace Pieces
variable (q r : Pieces F)

def compare : germOf q.apex ≅ germOf r.apex where
  hom := q.desc r.leg
  inv := r.desc q.leg
  hom_inv_id := by
    apply q.ext
    intro i
    rw [q.leg_desc_assoc,r.leg_desc,Category.comp_id]
  inv_hom_id := by
    apply r.ext
    intro i
    rw [r.leg_desc_assoc,q.leg_desc,Category.comp_id]

@[reassoc] theorem leg_compare (i : ι) : q.leg i ≫ (q.compare r).hom = r.leg i :=
  q.leg_desc _ _

variable {F' : ι → sources.GermRep} (p : Pieces F') (conjugation : sources.Conjugation)

/-- Conjugation preserves the coproduct of germs. -/
theorem bar_universal {Y : (shrink sources).Localization} (g : ∀ i, conjugation.germBar.obj (germOf (F' i)) ⟶
    Y) :
    ∃! m : conjugation.germBar.obj (germOf p.apex) ⟶ Y, ∀ i, conjugation.germBar.map (p.leg i) ≫ m = g i := by
  let a := conjugation.germReflection.toAdjunction
  obtain ⟨m, hm, hu⟩ := p.universal (fun i => a.homEquiv (germOf (F' i)) Y (g i))
  refine ⟨(a.homEquiv (germOf p.apex) Y).symm m, ?_, ?_⟩
  · intro i
    erw [← a.homEquiv_naturality_left_symm, hm, Equiv.symm_apply_apply]
  · intro k hk
    apply (a.homEquiv (germOf p.apex) Y).injective
    rw [Equiv.apply_symm_apply]
    apply hu
    intro i
    erw [← a.homEquiv_naturality_left, hk]

variable (f : ∀ i, (germs sources).obj (F i) ≅ conjugation.germBar.obj ((germs sources).obj (F' i)))

/-- Assemble the component isomorphisms into a single isomorphism. -/
def barIso : (germOf q.apex) ≅ conjugation.germBar.obj (germOf p.apex) := by
  let g := fun i => (f i).hom ≫ conjugation.germBar.map (p.leg i)
  have h := p.bar_universal conjugation (fun i => (f i).inv ≫ (q.leg i))
  refine ⟨q.desc g, h.choose, ?_, ?_⟩
  · apply q.ext
    intro i
    rw [q.leg_desc_assoc, Category.comp_id]
    unfold g
    rw [Category.assoc, h.choose_spec.1 i, Iso.hom_inv_id_assoc]
  · apply (p.bar_universal conjugation (fun i => conjugation.germBar.map (p.leg i))).unique
    · intro i
      rw [← Category.assoc, h.choose_spec.1 i, Category.assoc, q.leg_desc]
      unfold g
      rw [Iso.inv_hom_id_assoc]
    · intro i
      exact Category.comp_id _

@[reassoc] theorem leg_barIso (i : ι) :
    (q.leg i) ≫ (q.barIso p conjugation f).hom = (f i).hom ≫ conjugation.germBar.map (p.leg i) :=
  q.leg_desc (fun j => (f j).hom ≫ conjugation.germBar.map (p.leg j)) i

end Pieces
end Wormholes.Source.SmoothStack.GermRep
