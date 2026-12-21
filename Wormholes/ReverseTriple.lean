module

public import Wormholes.ProjectorImageIsos
public import Wormholes.TensoratorComponents
public import Wormholes.ProjectionTriangles
public import Wormholes.SwapUnit

/-!
# Reversal of three factors on represented projections

The two geometric paths reversing three boundary components restrict to
the same arrow on every represented projection. This is a consequence
of a source coherence identity, independent of tensorator coefficients.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}

/-- The two boundary-identification paths from `(A ⊗ B) ⊗ C` to
`C ⊗ (B ⊗ A)` agree. Composition is written in execution order from inside out. -/
def ReversalLaw (boundaryOps : BoundaryOps kets) : Prop :=
  ∀ A B C,
    boundaryOps.comp (boundaryOps.assoc C B A)
      (boundaryOps.comp (boundaryOps.swap A (disjointUnion.obj C B))
        (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.swap B C))
          (boundaryOps.assoc A B C))) =
      boundaryOps.comp (boundaryOps.swap (disjointUnion.obj B A) C) (boundaryOps.pair (boundaryOps.swap A B)
        (boundaryOps.ident C))

namespace SymmetricLaws

variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds}

/-- Composing restricted boundary maps restricts their geometric composite.
Support removes the intermediate projection. -/
theorem comp_post_val (u : boundaryOps.Iso X.obj Y.obj) (v : boundaryOps.Iso Y.obj V.obj)
    (f : X ⟶ Y) (g : Y ⟶ V)
    (hf : f.val = fun A => (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction u A).comp (X.projector A))
    (hg : g.val = fun A => (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction v A).comp
      (Y.projector A)) :
    (f ≫ g).val =
      fun A => (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.comp v u) A).comp
        (X.projector A) := by
  funext A
  ext x
  change g.val A (f.val A x) = symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.comp
    v u) A (X.projector A x)
  rw [hg, ContinuousLinearMap.comp_apply, f.property.2.1, hf,
    ContinuousLinearMap.comp_apply, symmetricLaws.ketBoundaryIsos.postFamily_comp partitionFunction
      symmetricLaws.posts]
  rfl

/-- The reversal identity descends to arbitrary projection objects carrying
regular Hilbert representatives. -/
theorem reverse_triple_hsProjector (h : boundaryOps.ReversalLaw)
    (x : X.HSProjector) (y : Y.HSProjector) (v : V.HSProjector) :
    (symmetricLaws.assocIso x y v).hom ≫ symmetricLaws.tensorMap (𝟙 X) (symmetricLaws.swapIso y v).hom ≫
      (symmetricLaws.swapIso x (symmetricLaws.prodHSProjector v y)).hom ≫ (symmetricLaws.assocIso v y x).hom =
        symmetricLaws.tensorMap (symmetricLaws.swapIso x y).hom (𝟙 V) ≫
          (symmetricLaws.swapIso (symmetricLaws.prodHSProjector y x) v).hom := by
  let f₁ := (symmetricLaws.assocIso x y v).hom
  let f₂ := symmetricLaws.tensorMap (𝟙 X) (symmetricLaws.swapIso y v).hom
  let f₃ := (symmetricLaws.swapIso x (symmetricLaws.prodHSProjector v y)).hom
  let f₄ := (symmetricLaws.assocIso v y x).hom
  let g₁ := symmetricLaws.tensorMap (symmetricLaws.swapIso x y).hom (𝟙 V)
  let g₂ := (symmetricLaws.swapIso (symmetricLaws.prodHSProjector y x) v).hom
  have hf₂ := symmetricLaws.tensorHom_post_val (X := X) (X' := X)
    (Y := symmetricLaws.prod Y V) (Y' := symmetricLaws.prod V Y) (boundaryOps.ident X.obj)
      (boundaryOps.swap Y.obj V.obj)
    (𝟙 X) (symmetricLaws.swapIso y v).hom (symmetricLaws.identity_post_val X) rfl
  have hg₁ := symmetricLaws.tensorHom_post_val (X := symmetricLaws.prod X Y) (X' := symmetricLaws.prod Y X)
    (Y := V) (Y' := V) (boundaryOps.swap X.obj Y.obj) (boundaryOps.ident V.obj)
    (symmetricLaws.swapIso x y).hom (𝟙 V) rfl (symmetricLaws.identity_post_val V)
  have h₁₂ := symmetricLaws.comp_post_val (X := symmetricLaws.prod (symmetricLaws.prod X Y) V)
    (Y := symmetricLaws.prod X (symmetricLaws.prod Y V)) (V := symmetricLaws.prod X (symmetricLaws.prod V Y))
    (boundaryOps.assoc X.obj Y.obj V.obj)
    (boundaryOps.pair (boundaryOps.ident X.obj) (boundaryOps.swap Y.obj V.obj)) f₁ f₂ rfl hf₂
  have h₁₂₃ := symmetricLaws.comp_post_val (X := symmetricLaws.prod (symmetricLaws.prod X Y) V)
    (Y := symmetricLaws.prod X (symmetricLaws.prod V Y)) (V := symmetricLaws.prod (symmetricLaws.prod V Y) X)
    (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident X.obj) (boundaryOps.swap Y.obj V.obj))
      (boundaryOps.assoc X.obj Y.obj V.obj))
    (boundaryOps.swap X.obj (disjointUnion.obj V.obj Y.obj)) (f₁ ≫ f₂) f₃ h₁₂ rfl
  have h₁₂₃₄ := symmetricLaws.comp_post_val (X := symmetricLaws.prod (symmetricLaws.prod X Y) V)
    (Y := symmetricLaws.prod (symmetricLaws.prod V Y) X) (V := symmetricLaws.prod V (symmetricLaws.prod Y X))
    (boundaryOps.comp (boundaryOps.swap X.obj (disjointUnion.obj V.obj Y.obj))
      (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident X.obj) (boundaryOps.swap Y.obj V.obj))
        (boundaryOps.assoc X.obj Y.obj V.obj)))
    (boundaryOps.assoc V.obj Y.obj X.obj) ((f₁ ≫ f₂) ≫ f₃) f₄ h₁₂₃ rfl
  have hg := symmetricLaws.comp_post_val (X := symmetricLaws.prod (symmetricLaws.prod X Y) V)
    (Y := symmetricLaws.prod (symmetricLaws.prod Y X) V) (V := symmetricLaws.prod V (symmetricLaws.prod Y X))
    (boundaryOps.pair (boundaryOps.swap X.obj Y.obj) (boundaryOps.ident V.obj))
    (boundaryOps.swap (disjointUnion.obj Y.obj X.obj) V.obj) g₁ g₂ hg₁ rfl
  have he := congrArg (fun s => fun A => (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction s A).comp
    ((symmetricLaws.prod (symmetricLaws.prod X Y) V).projector A)) (h X.obj Y.obj V.obj)
  apply Subtype.ext
  exact h₁₂₃₄.trans (he.trans hg.symm)

/-- The geometric reversal identity on the chosen simple representatives. -/
theorem reverse_triple (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (h : boundaryOps.ReversalLaw)
    (i j k : sectors.Index) :
    (symmetricLaws.assocSector sectors i j k).hom ≫ symmetricLaws.tensorMap (𝟙 (sectors.rep i))
      (symmetricLaws.swapSector sectors j k).hom ≫
      (symmetricLaws.swapIso (repHSProjector cylinders sectors i) (symmetricLaws.pairHSProjector sectors k
        j)).hom ≫
        (symmetricLaws.assocSector sectors k j i).hom =
      symmetricLaws.tensorMap (symmetricLaws.swapSector sectors i j).hom (𝟙 (sectors.rep k)) ≫
        (symmetricLaws.swapIso (symmetricLaws.pairHSProjector sectors j i)
          (repHSProjector cylinders sectors k)).hom :=
  symmetricLaws.reverse_triple_hsProjector h (repHSProjector cylinders sectors i)
    (repHSProjector cylinders sectors j) (repHSProjector cylinders sectors k)

end SymmetricLaws
end Wormholes.TracePairingData.BoundaryOps
