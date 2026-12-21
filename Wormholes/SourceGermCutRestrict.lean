module

public import Wormholes.SourceGermImage
public import Wormholes.SourceGermSide

/-!
# Restricting a boundary identification to one piece of a cut

A map landing in the smaller subset has a unique lift with the same
ambient representative. Away from the other closed piece, the two subsets agree locally and the lift omits the same side.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set Filter
open scoped Topology

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {S X : sources.GermRep}
  {K L : Set X.ambient.base.space} {side : Set S.ambient.base.space}

local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

theorem restrict_target (f : germOf S ⟶ germOf X) (k : K ⊆ X.carrier) (hf : spatialImage f ⊆ K) :
    ∃! g : germOf S ⟶ germOf (onSet X.ambient K), g ≫ sub X.ambient k = f := by
  obtain ⟨D,r,hr,p,hp⟩ := representative f
  have hm : MapsTo p.arrow.base.toFun D.carrier K := fun z hz =>
    hf ⟨_,congrArg Subtype.val (point_of_rep f r p hp ⟨z,hz⟩)⟩
  let q : D ⟶ onSet X.ambient K := ⟨p.arrow,hm⟩
  have he : q ≫ enlarge X.ambient k = p := hom_ext (Category.comp_id p.arrow)
  let _ := shrink_iso r hr
  let _ := sub_mono k
  let g := inv ((germFunctor).map r) ≫ (germFunctor).map q
  have hg : g ≫ sub X.ambient k = f := by
    unfold g sub
    erw [Category.assoc,← Functor.map_comp,he,← hp,IsIso.inv_hom_id_assoc]
  exact ⟨g,hg,fun _ h => (cancel_mono (sub X.ambient k)).mp (h.trans hg.symm)⟩

variable {f : (germs sources).obj S ⟶ (germs sources).obj X}
  {g : (germs sources).obj S ⟶ (germs sources).obj (onSet X.ambient K)}

theorem spatialImage_of_sub (k : K ⊆ X.carrier) (e : g ≫ sub X.ambient k = f) :
    spatialImage g = spatialImage f := by
  unfold spatialImage
  apply congrArg Set.range
  funext x
  erw [← e,point_comp,point_sub]

theorem OmitsSide.restrict_target (h : OmitsSide f side) (k : K ⊆ X.carrier)
    (e : g ≫ sub X.ambient k = f) (hc : X.carrier ⊆ K ∪ L)
    (hL : IsCompact L) (hd : Disjoint (spatialImage f) L) : OmitsSide g side := by
  obtain ⟨D,r,hr,p,hp⟩ := representative g
  let q : D ⟶ X := p ≫ enlarge X.ambient k
  have he : (germFunctor).map r ≫ f = (germFunctor).map q := by
    unfold q
    erw [← e,← Category.assoc,hp,Functor.map_comp]
    rfl
  apply OmitsSide.of_eventually r hr p hp
  intro z hz
  have hn : q.arrow.base z ∉ L :=
    disjoint_left.mp hd ⟨_,congrArg Subtype.val (point_of_rep f r q he ⟨z,hz⟩)⟩
  filter_upwards [h.on_rep r hr q he z hz, (q.arrow.base.continuous.tendsto z).eventually
    (hL.isClosed.isOpen_compl.eventually_mem hn)] with w hw ha
  exact ⟨fun hk => hw.mp (k hk), fun hs => (hc (hw.mpr hs)).resolve_right ha⟩

end Wormholes.Source.SmoothStack.GermRep
