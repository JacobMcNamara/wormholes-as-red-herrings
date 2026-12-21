module

public import Wormholes.SourceHigherSum
public import Wormholes.SourceGermFamilyMap

/-!
# Simultaneous homotopy of a finite family of boundary identifications

Combine the component homotopies on one compact subset. The universal
property of the family then transports the homotopy to any chosen model
of the disjoint union. In particular, embedded disjoint boundary identifications can all
be changed by a single automorphism in the identity component.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory

universe u v h v' u' w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {lifts : sources.LiftSpaces} {T : sources.GermRep}
  {ι : Type w} {D : ι → CoorientedGermRep sources}
local notation "germOf" => Functor.obj (germs sources)

private theorem combine (hs : SeparatedOnSums lifts) [Finite ι]
    (f g : ∀ i, germOf (D i).germRep ⟶ germOf T) (h : ∀ i, Homotopic lifts (f i) (g i)) :
    ∃ (X : sources.GermRep) (_ : IsCompact X.carrier) (p q : germOf X ⟶ germOf T), Homotopic lifts p q ∧
      ∀ i, ∃ m : germOf (D i).germRep ⟶ germOf X, m ≫ p = f i ∧ m ≫ q = g i := by
  refine Finite.induction_empty_option (P := fun α => ∀ (D : α → CoorientedGermRep sources)
    (f g : ∀ i, germOf (D i).germRep ⟶ germOf T), (∀ i, Homotopic lifts (f i) (g i)) →
      ∃ (X : sources.GermRep) (_ : IsCompact X.carrier) (p q : germOf X ⟶ germOf T), Homotopic lifts p q ∧
        ∀ i, ∃ m : germOf (D i).germRep ⟶ germOf X, m ≫ p = f i ∧ m ≫ q = g i) ?_ ?_ ?_ ι D f g h
  · intro α β e ih D f g h
    obtain ⟨X,hX,p,q,k,m⟩ := ih (D ∘ e) (fun i => f (e i)) (fun i => g (e i)) (fun i => h (e i))
    refine ⟨X,hX,p,q,k,fun i => ?_⟩
    obtain ⟨j,rfl⟩ := e.surjective i
    exact m j
  · intro D f g h
    let p := (germs sources).map (emptyHom T)
    exact ⟨emptyGermRep sources,isCompact_empty,p,p,.refl _,fun i => isEmptyElim i⟩
  · intro α _ ih D f g h
    obtain ⟨X,hX,p,q,k,m⟩ := ih (fun i => D (some i)) (fun i => f (some i))
      (fun i => g (some i)) (fun i => h (some i))
    let r := germSumCone (D none).compact hX
    refine ⟨sum (D none).germRep X,sum_compact (D none).compact hX,
      r.desc (f none) p,r.desc (g none) q,(h none).sum_desc hs k (D none).compact hX,?_⟩
    rintro (_ | i)
    · exact ⟨r.leftMap,r.desc_left _ _,r.desc_left _ _⟩
    · obtain ⟨a,ha,hb⟩ := m i
      refine ⟨a ≫ r.rightMap,?_,?_⟩
      · erw [Category.assoc,r.desc_right,ha]
      · erw [Category.assoc,r.desc_right,hb]

namespace BoundaryUnion
variable (boundaryUnion : BoundaryUnion D) {f g : ∀ i, (germs sources).obj (D i).germRep ⟶ (germs sources).obj T}

theorem homotopic_desc_iff (hs : SeparatedOnSums lifts) [Finite ι] :
    Homotopic lifts (boundaryUnion.desc f) (boundaryUnion.desc g) ↔ ∀ i, Homotopic lifts (f i) (g i) := by
  constructor
  · intro h i
    have he := h.pre (boundaryUnion.leg i)
    rwa [boundaryUnion.leg_desc,boundaryUnion.leg_desc] at he
  · intro h
    obtain ⟨X,_,p,q,k,t⟩ := combine hs f g h
    choose m hm hn using t
    have e : boundaryUnion.desc m ≫ p = boundaryUnion.desc f := by
      apply boundaryUnion.ext
      intro i
      rw [← Category.assoc,boundaryUnion.leg_desc,boundaryUnion.leg_desc,hm]
    have l : boundaryUnion.desc m ≫ q = boundaryUnion.desc g := by
      apply boundaryUnion.ext
      intro i
      rw [← Category.assoc,boundaryUnion.leg_desc,boundaryUnion.leg_desc,hn]
    rw [← e,← l]
    exact k.pre _

include boundaryUnion in
theorem homotopic_iff_target_iso (hs : SeparatedOnSums lifts) [Finite ι]
    (hi : ∀ i, Function.Injective (point (f i)))
    (hd : Pairwise fun i j => Disjoint (spatialImage (f i)) (spatialImage (f j))) :
    (∀ i, Homotopic lifts (f i) (g i)) ↔
      ∃ e : germOf T ≅ germOf T, Homotopic lifts e.hom (𝟙 _) ∧ ∀ i, f i ≫ e.hom = g i := by
  rw [← boundaryUnion.homotopic_desc_iff hs,
    Homotopic.iff_target_iso boundaryUnion.apex.compact (boundaryUnion.injective_desc f hi hd)]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  constructor
  · intro h i
    rw [← boundaryUnion.leg_desc f i,Category.assoc,h,boundaryUnion.leg_desc]
  · intro h
    apply boundaryUnion.ext
    intro i
    rw [← Category.assoc,boundaryUnion.leg_desc,boundaryUnion.leg_desc,h]

end BoundaryUnion
end Wormholes.Source.SmoothStack.GermRep
