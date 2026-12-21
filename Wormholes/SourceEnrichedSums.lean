module

public import Wormholes.SourceEnrichedSmooth
public import Wormholes.SourceHigherSum

/-!
# Higher identifications of 𝓧-structures on disjoint unions

The simplicial comparison with a product over disjoint summands is
an isomorphism. In each degree the original union, viewed by the
constant simplex functor, already supplies a global object. The
prestack condition glues the maps to an arbitrary target.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothPresentation

open CategoryTheory Opposite Wormholes.Spatial.Germ SmoothStack
open scoped Simplicial

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  (A : SmoothPresentation.{u,v,h,v',u'} smoothModel)

local notation "diagram" => A.diagram
variable (X Y T : A.stack.XManifold) (f : (sumCone X Y).apex.base ⟶ T.base)
  (n : SimplexCategoryᵒᵖ)

local notation "U" => sumCone X Y
local notation "constantDiagram" => A.diagram.constant n

theorem lift_pair (p : (constantDiagram).obj X ⟶ (constantDiagram).obj T) (q : (constantDiagram).obj Y ⟶ (constantDiagram).obj T)
    (hp : p.base = (U).leftMap.base ≫ f) (hq : q.base = (U).rightMap.base ≫ f) :
    ∃! t : (constantDiagram).obj (U).apex ⟶ (constantDiagram).obj T, t.base = f ∧
      (constantDiagram).map (U).leftMap ≫ t = p ∧ (constantDiagram).map (U).rightMap ≫ t = q := by
  let V : Bool → (diagram).Total n := Bool.rec ((constantDiagram).obj X) ((constantDiagram).obj Y)
  let i : ∀ b, V b ⟶ (constantDiagram).obj (U).apex :=
    fun b => Bool.rec ((constantDiagram).map (U).leftMap) ((constantDiagram).map (U).rightMap) b
  let r : ∀ b, V b ⟶ (constantDiagram).obj T := fun b => Bool.rec p q b
  have hm : ∀ b, Mono (i b).base := by
    rintro (_|_)
    · exact Spacetime.inl_mono X.base Y.base
    · exact Spacetime.inr_mono X.base Y.base
  have hc : Sieve.ofArrows (fun b => (V b).base) (fun b => (i b).base) ∈
      Spacetime.site smoothModel ((constantDiagram).obj (U).apex).base := by
    apply (Spacetime.mem_site_iff _).mpr
    intro z
    rcases sumCone_cover X Y z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact ⟨_,_,Sieve.ofArrows_mk _ _ false,x,rfl⟩
    · exact ⟨_,_,Sieve.ofArrows_mk _ _ true,y,rfl⟩
  have hd : ∀ ⦃a b : Bool⦄, a ≠ b → ∀ {W : Spacetime.{u} smoothModel}
      (s : W ⟶ (V a).base) (t : W ⟶ (V b).base),
      s ≫ (i a).base = t ≫ (i b).base → (⊥ : Sieve W) ∈ Spacetime.site smoothModel W := by
    rintro (_|_) (_|_) h W s t e <;> try exact (h rfl).elim
    all_goals
      apply (Spacetime.mem_site_iff _).mpr
      intro z
      have ex := congrArg (fun k : W ⟶ ((constantDiagram).obj (U).apex).base => k z) e
      cases ex
  have hr (b : Bool) : (i b).base ≫ f = (r b).base := by
    cases b
    · exact hp.symm
    · exact hq.symm
  have : ∀ W : Spacetime.{u} smoothModel, IsGroupoid
      (((diagram).value.obj n).toPseudofunctor'.obj (.mk (op W))) := (diagram).groupoids n
  obtain ⟨t,⟨ht,he⟩,hu⟩ := DisjointCover.desc (Y := (constantDiagram).obj T) i hc hd f r hr
  refine ⟨t,⟨ht,he false,he true⟩,?_⟩
  rintro t' ⟨ht',h₁,h₂⟩
  refine hu t' ⟨ht',?_⟩
  rintro (_|_)
  · exact h₁
  · exact h₂

/-- Disjoint descent for the space of all identification of the 𝓧-structures. -/
theorem sumComparison_isIso : IsIso (sumComparison A.liftSpaces X Y T f) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro n
  apply (isIso_iff_bijective _).mpr
  constructor
  · intro a b h
    have h₁ := congrArg (fun t => t.1.val) h
    have h₂ := congrArg (fun t => t.2.val) h
    exact Subtype.ext ((A.lift_pair X Y T f n _ _
      (congrArg (fun k => (U).leftMap.base ≫ k) a.property)
      (congrArg (fun k => (U).rightMap.base ≫ k) a.property)).unique
        ⟨a.property,rfl,rfl⟩ ⟨b.property,h₁.symm,h₂.symm⟩)
  · rintro ⟨p,q⟩
    obtain ⟨t,⟨ht,hp,hq⟩,_⟩ := A.lift_pair X Y T f n p.val q.val p.property q.property
    exact ⟨⟨t,ht⟩,Prod.ext (Subtype.ext hp) (Subtype.ext hq)⟩

/-- In particular, the lifting and boundary identification theorems for higher
identifications apply without a separate separation assumption. -/
theorem separated : SeparatedOnSums A.liftSpaces :=
  .of_iso A.sumComparison_isIso

end Wormholes.Source.SmoothPresentation
