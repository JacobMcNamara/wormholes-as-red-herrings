module

public import Wormholes.SourceOpenJoin
public import Wormholes.SourceDoubleMap
public import Wormholes.GermDoubleSmooth

/-!
# A smooth join from a transition with closed graph

The open part of the double gives the ambient manifold. The domains of
its two charts contain the original subsets. Their exact intersection
is parametrized by restricting the two boundary maps to a common open set.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

universe u v h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {S X Y : Spacetime.{u} smoothModel}

theorem join_of_transition (p : S ⟶ X) (q : S ⟶ Y)
    {D : Set S.space} {K : Set X.space} {L : Set Y.space}
    (e : OpenPartialHomeomorph X.space Y.space)
    (fwd : ContMDiffOn smoothModel smoothModel ∞ e e.source) (rev : ContMDiffOn smoothModel smoothModel ∞
      e.symm e.target)
    (hp : Set.MapsTo p.toFun D K) (hq : Set.MapsTo q.toFun D L) (hne : D.Nonempty)
    (hsrc : e.source ⊆ Set.range p.toFun) (hD : ∀ z ∈ D, p z ∈ e.source)
    (eq : ∀ z, p z ∈ e.source → e (p z) = q z)
    {U : Set X.space} {V : Set Y.space} (hu : IsOpen U) (hv : IsOpen V)
    (ku : K ⊆ U) (lv : L ⊆ V) (hg : Double.GraphClosed e U V) :
    Nonempty (OpenJoin p q D K L) := by
  let O := Double.patch e U V
  have ho : IsOpen O := Double.patch_open e hu hv
  have hk : K ⊆ Double.left e ⁻¹' O := fun x hx => Or.inl ⟨x,ku hx,rfl⟩
  have hl : L ⊆ Double.right e ⁻¹' O := fun y hy => Or.inr ⟨y,lv hy,rfl⟩
  obtain ⟨z,hz⟩ := hne
  let _ : Nonempty X.space := ⟨p z⟩
  let _ : Nonempty Y.space := ⟨q z⟩
  let _ : Nonempty O := ⟨Double.left e (p z),hk (hp hz)⟩
  let _ : T2Space O := Double.t2_patch e hg
  obtain ⟨charts,hman,fl,il,fr,ir⟩ := Double.atlas e ho fwd rev
  let _ : ChartedSpace ModelSpace O := charts
  let _ : IsManifold smoothModel ∞ O := hman
  let Z : Spacetime.{u} smoothModel := { space := O }
  let a := Double.leftLift e ho
  let b := Double.rightLift e ho
  let U₀ : Opens X.space := ⟨a.source,a.open_source⟩
  let V₀ : Opens Y.space := ⟨b.source,b.open_source⟩
  have hU : K ⊆ U₀ := by
    change K ⊆ (Double.leftLift e ho).source
    rwa [Double.leftLift_source]
  have hV : L ⊆ V₀ := by
    change L ⊆ (Double.rightLift e ho).source
    rwa [Double.rightLift_source]
  let W : Opens S.space :=
    ⟨p.toFun ⁻¹' (e.source ∩ a.source) ∩ q.toFun ⁻¹' b.source,
      ((e.open_source.inter a.open_source).preimage p.continuous).inter
        (b.open_source.preimage q.continuous)⟩
  have hW : D ⊆ W := fun x hx => ⟨⟨hD x hx,hU (hp hx)⟩,hV (hq hx)⟩
  let l := openLiftTo U₀ (S.incl W ≫ p) (fun x => x.property.1.2)
  let r := openLiftTo V₀ (S.incl W ≫ q) (fun x => x.property.2)
  let i : X.openPart U₀ ⟶ Z := partialArrow a fl il U₀ (Set.Subset.refl _)
  let j : Y.openPart V₀ ⟶ Z := partialArrow b fr ir V₀ (Set.Subset.refl _)
  refine ⟨⟨Z,U₀,V₀,W,hU,hV,hW,l,r,rfl,rfl,i,j,
    partialArrow_injective (Y := Z) a fl il U₀ (Set.Subset.refl _),
    partialArrow_injective (Y := Z) b fr ir V₀ (Set.Subset.refl _),?_,?_,?_⟩⟩
  · intro x
    rcases Double.charts_cover e ho x with hx | hx
    · exact Or.inl ⟨⟨a.symm x,a.map_target hx⟩,a.right_inv hx⟩
    · exact Or.inr ⟨⟨b.symm x,b.map_target hx⟩,b.right_inv hx⟩
  · apply hom_ext
    intro x
    exact (Double.charts_eq e ho x.property.1.2 x.property.2).mpr
      ⟨x.property.1.1,eq x.val x.property.1.1⟩
  · intro x y hxy
    obtain ⟨hx,he⟩ := (Double.charts_eq e ho x.property y.property).mp hxy
    obtain ⟨t,ht⟩ := hsrc hx
    have hp' : p t ∈ e.source := ht.symm ▸ hx
    have hq' : q t = y.val := (eq t hp').symm.trans ((congrArg e ht).trans he)
    have hw : t ∈ W := ⟨⟨hp',ht.symm ▸ x.property⟩,
      show q t ∈ b.source from hq'.symm ▸ y.property⟩
    exact ⟨⟨t,hw⟩,Subtype.ext ht,Subtype.ext hq'⟩

end Wormholes.Spatial.Germ.Spacetime
