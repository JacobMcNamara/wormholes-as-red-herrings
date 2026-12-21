module

public import Wormholes.SourceGermClosure

/-!
# Changing the parametrization of both boundaries in a self-gluing
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

variable {f g : (germs sources).obj S ⟶ (germs sources).obj X} {m : (germs sources).obj X ⟶
  (germs sources).obj T} {closedClass : sources.ClosedIsoClass}

theorem SelfGluingCoequalizer.pre_iso (h : SelfGluingCoequalizer f g m) (e : germOf Y ≅ germOf S) :
    SelfGluingCoequalizer (e.hom ≫ f) (e.hom ≫ g) m := by
  refine ⟨by rw [Category.assoc,h.agree,Category.assoc],?_,h.onto,?_⟩
  · intro R z hz
    rw [Category.assoc,Category.assoc] at hz
    exact h.universal z ((cancel_epi e.hom).mp hz)
  · have leg (k : germOf S ⟶ germOf X) (z : S.carrier) :
        point (e.hom ≫ k) (point e.inv z) = point k z := by
      rw [← point_comp,e.inv_hom_id_assoc]
    intro x y hxy
    rcases h.fibers _ _ hxy with rfl | ⟨z,rfl,rfl⟩ | ⟨z,rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_,leg f z,leg g z⟩)
    · exact Or.inr (Or.inr ⟨_,leg f z,leg g z⟩)

theorem ClosureClass.pre_iso (h : ClosureClass f g closedClass) (e : germOf Y ≅ germOf S) :
    ClosureClass (e.hom ≫ f) (e.hom ≫ g) closedClass := by
  obtain ⟨T,m,p,b,i,hb⟩ := h
  exact ⟨T,m,p.pre_iso e,b,i,hb⟩

theorem closure_pre_iso_iff (e : germOf Y ≅ germOf S) :
    ClosureClass (e.hom ≫ f) (e.hom ≫ g) closedClass ↔ ClosureClass f g closedClass := by
  refine ⟨fun h => ?_,fun h => h.pre_iso e⟩
  have u := h.pre_iso e.symm
  rw [Iso.symm_hom,e.inv_hom_id_assoc,e.inv_hom_id_assoc] at u
  exact u

end Wormholes.Source.SmoothStack.GermRep
