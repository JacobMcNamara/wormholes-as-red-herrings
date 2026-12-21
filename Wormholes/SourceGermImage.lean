module

public import Wormholes.SourceGermSplit
public import Wormholes.SourceGermInjective

/-!
# An embedding of a germ along a compact subset identifies it with its image
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

/-- Restricting the neighborhood on which two maps agree suffices
to cancel any monomorphism represented on the entire target. -/
theorem map_mono (i : X ⟶ Y) [Mono i] : Mono ((germFunctor).map i) where
  right_cancellation {U} f g h := by
    let S := (Localization.Construction.objEquiv (shrink sources)).symm U
    change germOf S ⟶ germOf X at f g
    obtain ⟨D,s,hs,p,q,hp,hq⟩ := simultaneous_representative f g
    have he : (germFunctor).map (p ≫ i) = (germFunctor).map (q ≫ i) := by
      erw [Functor.map_comp,Functor.map_comp,← hp,← hq,Category.assoc,Category.assoc,h]
      rfl
    obtain ⟨W,t,ht,e⟩ := (map_eq_iff _ _).mp he
    have eq : t ≫ p = t ≫ q := (cancel_mono i).mp (by rw [Category.assoc,Category.assoc,e])
    let _ := shrink_iso s hs
    let _ := shrink_iso t ht
    apply (cancel_epi ((germFunctor).map s)).mp
    rw [hp,hq]
    apply (cancel_epi ((germFunctor).map t)).mp
    rw [← Functor.map_comp,← Functor.map_comp,eq]

theorem sub_mono {M : sources.XManifold} {K L : Set M.base.space} (u : K ⊆ L) : Mono (sub M u) := by
  let _ := mono_of_injective (enlarge M u) (fun _ _ e => e)
  exact map_mono _

/-- The comparison with the induced ambient germ is unique over the
original region. Equality here includes the identification of the 𝓧-structure. -/
theorem image_iso {M : sources.XManifold} {K L : Set M.base.space}
    (f : germOf S ⟶ germOf (onSet M L)) (u : K ⊆ L) (hs : IsCompact S.carrier)
    (hf : Function.Injective (point f)) (he : spatialImage f = K) :
    ∃! e : germOf S ≅ germOf (onSet M K), e.hom ≫ sub M u = f := by
  obtain ⟨D,s,h,p,hp,eq⟩ := embedding_representative hs f hf
  have range : p.arrow.base.toFun '' D.carrier = K := by
    rw [← he]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,congrArg Subtype.val (point_of_rep f s p eq ⟨y,hy⟩)⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨y,hy,ey⟩ := h.2 z.property
      have e : (⟨s.arrow.base y,s.valid hy⟩ : S.carrier) = z := Subtype.ext ey
      exact ⟨y,hy,congrArg Subtype.val ((point_of_rep f s p eq ⟨y,hy⟩).symm.trans
        (congrArg (point f) e))⟩
  let q : D ⟶ onSet M K := ⟨p.arrow,fun y hy => range ▸ Set.mem_image_of_mem _ hy⟩
  have hq : shrink sources q := ⟨hp,range.ge⟩
  have e : q ≫ enlarge M u = p := hom_ext (Category.comp_id _)
  let _ := shrink_iso s h
  let _ := shrink_iso q hq
  let _ := sub_mono u
  let d := (asIso ((germFunctor).map s)).symm ≪≫ asIso ((germFunctor).map q)
  have hd : d.hom ≫ sub M u = f := by
    change (inv ((germFunctor).map s) ≫ (germFunctor).map q) ≫ (germFunctor).map (enlarge M u) = _
    rw [Category.assoc,← Functor.map_comp,e,← eq,IsIso.inv_hom_id_assoc]
  exact ⟨d,hd,fun _ h => Iso.ext ((cancel_mono (sub M u)).mp (h.trans hd.symm))⟩

end Wormholes.Source.SmoothStack.GermRep
