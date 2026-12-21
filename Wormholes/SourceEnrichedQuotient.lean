module

public import Wormholes.SourceEnrichedCongruence

/-!
# Isomorphisms of germs modulo homotopies of 𝓧-identifications

An arrow homotopic to an identity already becomes invertible under
localization at neighborhoods. Consequently quotienting by homotopies
reflects isomorphisms. Every isomorphism of the quotient has an actual
𝓧-isomorphism of germs as representative.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory SmoothStack.GermRep

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

theorem SmoothStack.GermRep.Homotopic.isIso_of_id {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
    {S : sources.LiftSpaces} {X : sources.GermRep} {f : (germs sources).obj X ⟶ (germs sources).obj X}
    (h : Homotopic S f (𝟙 _)) : IsIso f := by
  obtain ⟨T,t,ht,p,q,hp,hq,e⟩ := h
  rw [Category.comp_id] at hq
  obtain ⟨U,u,hu,he⟩ := (map_eq_iff t q).mp hq
  have hb : (u ≫ p).arrow.base = (u ≫ t).arrow.base := by
    rw [he]
    exact (e.pre u.arrow).base
  have hut := (shrink sources).comp_mem _ _ hu ht
  have hup : shrink sources (u ≫ p) := by
    unfold shrink
    rw [hb]
    exact hut
  have hi := shrink_iso _ hut
  have hf := shrink_iso _ hup
  apply IsIso.of_isIso_fac_left (f := (germs sources).map (u ≫ t)) (h := (germs sources).map (u ≫ p))
  rw [Functor.map_comp,Category.assoc,hp,Functor.map_comp]

namespace SmoothPresentation

variable (A : SmoothPresentation.{u,v,h,v',u'} smoothModel)

local notation "germOf" => Functor.obj (germs A.stack)

/-- The comparison from actual germs to their homotopy classes. -/
abbrev project := Quotient.functor A.germRelation

private theorem iso_of_map {X Y : A.stack.GermRep} (f : germOf X ⟶ germOf Y)
    (h : IsIso (A.project.map f)) : IsIso f := by
  obtain ⟨g,hg⟩ := A.project.map_surjective (inv (A.project.map f))
  have hf : IsIso (f ≫ g) := by
    apply Homotopic.isIso_of_id (S := A.liftSpaces)
    apply (A.map_eq_iff_homotopic _ _).mp
    change A.project.map _ = A.project.map _
    rw [Functor.map_comp,hg,IsIso.hom_inv_id,A.project.map_id]
  have hh : IsIso (g ≫ f) := by
    apply Homotopic.isIso_of_id (S := A.liftSpaces)
    apply (A.map_eq_iff_homotopic _ _).mp
    change A.project.map _ = A.project.map _
    rw [Functor.map_comp,hg,IsIso.inv_hom_id,A.project.map_id]
  have : Epi f := epi_of_epi g f
  have hr : f ≫ g ≫ inv (f ≫ g) = 𝟙 _ := by rw [← Category.assoc,IsIso.hom_inv_id]
  exact ⟨⟨g ≫ inv (f ≫ g),hr,(cancel_epi f).mp (by
    rw [← Category.assoc,hr,Category.id_comp,Category.comp_id])⟩⟩

instance reflects : A.project.ReflectsIsomorphisms where
  reflects := by
    rintro ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩ f h
    exact A.iso_of_map (X := X) (Y := Y) f h

theorem lift_iso {X Y : (shrink A.stack).Localization} (i : A.project.obj X ≅ A.project.obj Y) :
    ∃ e : X ≅ Y, A.project.mapIso e = i := by
  obtain ⟨f,hf⟩ := A.project.map_surjective i.hom
  have : IsIso (A.project.map f) := hf.symm ▸ i.isIso_hom
  have : IsIso f := isIso_of_reflects_iso f A.project
  exact ⟨asIso f,Iso.ext hf⟩

end SmoothPresentation
end Wormholes.Source
