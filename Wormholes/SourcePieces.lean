module

public import Wormholes.SourceGermSumPoints
public import Wormholes.SourceGermFamilyBase

/-!
# Disjoint unions of compact regions

The categorical coproduct in germs has the indicated disjoint
partition of its points. This applies to entire compact regions,
including the interiors, without assigning sides to them.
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

structure Pieces (F : ι → sources.GermRep) where
  apex : sources.GermRep
  compact : IsCompact apex.carrier
  compact_piece : ∀ i, IsCompact (F i).carrier
  leg : ∀ i, germOf (F i) ⟶ germOf apex
  cover : ∀ x : apex.carrier, ∃ i y, point (leg i) y = x
  inj : ∀ i, Function.Injective (point (leg i))
  index : ∀ {i j} (x : (F i).carrier) (y : (F j).carrier),
    point (leg i) x = point (leg j) y → i = j
  universal : ∀ {U : (shrink sources).Localization} (f : ∀ i, germOf (F i) ⟶ U),
    ∃! m : germOf apex ⟶ U, ∀ i, leg i ≫ m = f i

namespace Pieces
variable (q : Pieces F) {U : (shrink sources).Localization}

theorem ext {f g : germOf q.apex ⟶ U} (h : ∀ i, q.leg i ≫ f = q.leg i ≫ g) : f = g :=
  (q.universal (fun i => q.leg i ≫ g)).unique h (fun _ => rfl)

def desc (f : ∀ i, germOf (F i) ⟶ U) : germOf q.apex ⟶ U :=
  (q.universal f).choose

@[reassoc] theorem leg_desc (f : ∀ i, germOf (F i) ⟶ U) (i : ι) :
    q.leg i ≫ q.desc f = f i := (q.universal f).choose_spec.1 i

theorem point_desc (f : ∀ i, germOf (F i) ⟶ germOf T) (i : ι) (x : (F i).carrier) :
    point (q.desc f) (point (q.leg i) x) = point (f i) x := by
  rw [← point_comp,q.leg_desc]

theorem desc_inj (f : ∀ i, germOf (F i) ⟶ germOf T) (hi : ∀ i, Function.Injective (point (f i)))
    (hd : ∀ {i j} (x : (F i).carrier) (y : (F j).carrier),
      point (f i) x = point (f j) y → i = j) :
    Function.Injective (point (q.desc f)) := by
  intro x y e
  obtain ⟨i,a,rfl⟩ := q.cover x
  obtain ⟨j,b,rfl⟩ := q.cover y
  rw [q.point_desc,q.point_desc] at e
  obtain rfl := hd a b e
  exact congrArg (point (q.leg i)) (hi i e)

def ofEmpty (D : ι → sources.GermRep) [IsEmpty ι] : Pieces D where
  apex := emptyGermRep sources
  compact := isCompact_empty
  compact_piece i := isEmptyElim i
  leg i := isEmptyElim i
  cover x := x.property.elim
  inj i := isEmptyElim i
  index {i} := isEmptyElim i
  universal {U} _ :=
    ⟨(emptyGermRepInitial sources).to U,fun i => isEmptyElim i,
      fun _ _ => (emptyGermRepInitial sources).hom_ext _ _⟩

def reindex (D : κ → sources.GermRep) (e : ι ≃ κ) (s : Pieces (D ∘ e)) : Pieces D := by
  let B (j : κ) := germOf (D j)
  let l (j : κ) : germOf (D j) ⟶ germOf s.apex :=
    eqToHom (congrArg B (e.apply_symm_apply j).symm) ≫ s.leg (e.symm j)
  have hl (i : ι) : l (e i) = s.leg i := by
    have h (j : ι) (he : i = j) :
        eqToHom (congrArg (B ∘ e) he) ≫ s.leg j = s.leg i := by
      subst j
      rw [eqToHom_refl,Category.id_comp]
    exact h _ (e.symm_apply_apply i).symm
  refine ⟨s.apex,s.compact,?_,l,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact s.compact_piece i
  · intro x
    obtain ⟨i,y,hy⟩ := s.cover x
    exact ⟨e i,y,by rw [hl]; exact hy⟩
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [hl]
    exact s.inj i
  · intro j k
    obtain ⟨i,rfl⟩ := e.surjective j
    obtain ⟨b,rfl⟩ := e.surjective k
    rw [hl,hl]
    exact fun x y h => congrArg e (s.index (i := i) (j := b) x y h)
  · intro T f
    obtain ⟨m,hm,hu⟩ := s.universal fun i => f (e i)
    refine ⟨m,?_,fun g hg => hu g (fun i => ?_)⟩
    · intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [hl]
      exact hm i
    · rw [← hl]
      exact hg (e i)

end Pieces
end Wormholes.Source.SmoothStack.GermRep
