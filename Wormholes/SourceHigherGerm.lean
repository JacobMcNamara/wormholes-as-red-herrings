module

public import Wormholes.SourceHigherLifts
public import Wormholes.SourceGermInjective

/-!
# Varying the identification of 𝓧-structures near a compact subset

Two 𝓧-preserving local diffeomorphisms of germs are related if some common representatives
belong to one component of the space of lifts of the same smooth map.
For an embedding along a compact subset this is precisely the orbit of the
identity component of the target automorphisms. The automorphism can be
taken over the identity on the whole target manifold.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u' s
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}

/-- Simplicial spaces of identifications of 𝓧-structures over a local diffeomorphism.
Only the vertices and restrictions are used here. -/
abbrev LiftSpaces (sources : SmoothStack.{u,v,h,v',u'} smoothModel) :=
  SimplicialLifts.{_,_,_,_,s} (Pseudofunctor.CoGrothendieck.forget sources.value)

namespace GermRep
variable {W X Y Z : sources.GermRep}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

/-- A common neighborhood in the domain, with a homotopy of the identifications
over a fixed underlying map. -/
def Homotopic (lifts : sources.LiftSpaces) (f g : germOf X ⟶ germOf Y) : Prop :=
  ∃ (T : sources.GermRep) (t : T ⟶ X) (_ : shrink sources t) (p q : T ⟶ Y),
    (germFunctor).map t ≫ f = (germFunctor).map p ∧ (germFunctor).map t ≫ g = (germFunctor).map q ∧
      lifts.Related p.arrow q.arrow

namespace Homotopic
variable {lifts : sources.LiftSpaces} {f g k : (germs sources).obj X ⟶ (germs sources).obj Y}

@[refl] theorem refl (f : germOf X ⟶ germOf Y) : Homotopic lifts f f := by
  obtain ⟨T,t,ht,p,hp⟩ := representative f
  exact ⟨T,t,ht,p,p,hp,hp,.refl _⟩

@[symm] theorem symm (h : Homotopic lifts f g) : Homotopic lifts g f := by
  obtain ⟨T,t,ht,p,q,hp,hq,e⟩ := h
  exact ⟨T,t,ht,q,p,hq,hp,e.symm⟩

theorem trans (h : Homotopic lifts f g) (d : Homotopic lifts g k) : Homotopic lifts f k := by
  obtain ⟨T,t,ht,p,q,hp,hq,e⟩ := h
  obtain ⟨U,u,hu,r,l,hr,hl,b⟩ := d
  obtain ⟨V,v,hv,i,hi⟩ := pull_shrink u t ht
  have he : (germFunctor).map (i ≫ q) = (germFunctor).map (v ≫ r) := by
    rw [Functor.map_comp, ← hq, ← Category.assoc, ← Functor.map_comp, ← hi,
      Functor.map_comp, Category.assoc, hr, Functor.map_comp]
  obtain ⟨D,a,ha,hd⟩ := (map_eq_iff _ _).mp he
  refine ⟨D,a ≫ v ≫ u,(shrink sources).comp_mem _ _ ha ((shrink sources).comp_mem _ _ hv hu),
    a ≫ i ≫ p,a ≫ v ≫ l,?_,?_,?_⟩
  · rw [hi, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hp,
      Functor.map_comp, Functor.map_comp]
  · rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hl,
      Functor.map_comp, Functor.map_comp]
  · have h' : lifts.Related (a ≫ i ≫ p).arrow (a ≫ i ≫ q).arrow := (e.pre i.arrow).pre a.arrow
    rw [hd] at h'
    exact h'.trans ((b.pre v.arrow).pre a.arrow)

theorem pre (h : Homotopic lifts f g) (m : germOf W ⟶ germOf X) :
    Homotopic lifts (m ≫ f) (m ≫ g) := by
  obtain ⟨T,t,ht,p,q,hp,hq,e⟩ := h
  obtain ⟨U,u,hu,r,hr⟩ := representative m
  obtain ⟨V,v,hv,i,hi⟩ := pull_shrink r t ht
  refine ⟨V,v ≫ u,(shrink sources).comp_mem _ _ hv hu,i ≫ p,i ≫ q,?_,?_,e.pre i.arrow⟩
  · rw [Functor.map_comp, Category.assoc, ← Category.assoc ((germFunctor).map u), hr,
      ← Category.assoc, ← Functor.map_comp, hi, Functor.map_comp, Category.assoc, hp,
      Functor.map_comp]
  · rw [Functor.map_comp, Category.assoc, ← Category.assoc ((germFunctor).map u), hr,
      ← Category.assoc, ← Functor.map_comp, hi, Functor.map_comp, Category.assoc, hq,
      Functor.map_comp]

theorem point_eq (h : Homotopic lifts f g) : point f = point g := by
  obtain ⟨T,t,ht,p,q,hp,hq,e⟩ := h
  have hb : p.arrow.base = q.arrow.base := e.base
  funext x
  obtain ⟨y,hy,ey⟩ := ht.2 x.property
  have he : (⟨t.arrow.base y,t.valid hy⟩ : X.carrier) = x := Subtype.ext ey
  rw [← he, point_of_rep f t p hp ⟨y,hy⟩, point_of_rep g t q hq ⟨y,hy⟩]
  exact Subtype.ext (congrArg (fun m => m.toFun y) hb)

/-- Shrink the common representatives to one embedding, then lift the
homotopy along restriction from the target to that embedded neighborhood. -/
theorem extend (h : Homotopic lifts f g) (hc : IsCompact X.carrier)
    (hi : Function.Injective (point f)) :
    ∃ k : Y ⟶ Y, k.arrow.base = 𝟙 _ ∧ lifts.Related k.arrow (𝟙 Y.ambient) ∧
      f ≫ (germFunctor).map k = g := by
  obtain ⟨T,t,ht,p,q,hp,hq,e⟩ := h
  have inj : Set.InjOn p.arrow.base.toFun T.carrier := by
    intro x hx y hy hxy
    have eq := (point_of_rep f t p hp ⟨x,hx⟩).trans
      ((Subtype.ext hxy).trans (point_of_rep f t p hp ⟨y,hy⟩).symm)
    exact ht.1 (congrArg Subtype.val (hi eq))
  obtain ⟨U,hu,hU⟩ := injective_open (compact_of_shrink t ht hc) p inj
  let i := T.incl U
  have mi := Spacetime.mono_of_injective (i ≫ p).arrow.base
    (fun x y he => Subtype.ext (hU x.property y.property he))
  obtain ⟨k,hk,hk',he⟩ := (e.pre i.arrow).extend mi
  change k.base = 𝟙 Y.ambient.base at hk
  let r : Y ⟶ Y := ⟨k,fun x hx => by rw [hk]; exact hx⟩
  have hr : (i ≫ p) ≫ r = i ≫ q := hom_ext he
  refine ⟨r,hk,hk',?_⟩
  let _ := shrink_iso t ht
  let _ := shrink_iso i (T.incl_shrink U hu)
  apply (cancel_epi ((germFunctor).map i ≫ (germFunctor).map t)).mp
  rw [Category.assoc, ← Category.assoc ((germFunctor).map t), hp,
    ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hr,
    Category.assoc, hq, Functor.map_comp]

theorem iff_target_iso (hc : IsCompact X.carrier) (hi : Function.Injective (point f)) :
    Homotopic lifts f g ↔
      ∃ e : germOf Y ≅ germOf Y, Homotopic lifts e.hom (𝟙 _) ∧ f ≫ e.hom = g := by
  constructor
  · intro h
    obtain ⟨k,hk,hr,he⟩ := h.extend hc hi
    have hs : shrink sources k := by
      constructor
      · rw [hk]
        exact Function.injective_id
      · intro x hx
        exact ⟨x,hx,by rw [hk]; rfl⟩
    let _ := shrink_iso k hs
    refine ⟨asIso ((germFunctor).map k),⟨Y,𝟙 Y,(shrink sources).id_mem _,k,𝟙 Y,?_,?_,hr⟩,he⟩
    · rw [(germFunctor).map_id, Category.id_comp]; rfl
    · rw [Category.comp_id]
  · rintro ⟨e,h,rfl⟩
    simpa only [Category.comp_id] using h.symm.pre f

end Homotopic
end GermRep
end Wormholes.Source.SmoothStack
