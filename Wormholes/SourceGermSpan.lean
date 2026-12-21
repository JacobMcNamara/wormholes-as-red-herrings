module

public import Wormholes.SourceGermGluingSquare
public import Wormholes.SourceGermUnion
public import Wormholes.SourceOpenJoin

/-!
# Gluing germs of spacetime by descent on an open cover (§3.1)

The maps from the common boundary specify the identification
of 𝓧-structures on the overlap. Descent gives an 𝓧-structure on
the union. Identifying the compact regions with their images gives
the gluing square for maps of germs. For a higher sheaf this gives
existence of an extension of compatible maps.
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

theorem glue_ambient (p : S ⟶ X) (q : S ⟶ Y) {B : Spacetime.{u} smoothModel}
    (i : X.ambient.base ⟶ B) (j : Y.ambient.base ⟶ B)
    (hi : Function.Injective i.toFun) (hj : Function.Injective j.toFun)
    (hc : ∀ x, x ∈ Set.range i.toFun ∨ x ∈ Set.range j.toFun)
    (hs : IsPullback p.arrow.base q.arrow.base i j) :
    ∃ (z : sources.XStructure B) (a : X.ambient ⟶ sources.withStructure B z) (b : Y.ambient ⟶
      sources.withStructure B z),
      a.base = i ∧ b.base = j ∧ p.arrow ≫ a = q.arrow ≫ b := by
  let v : ∀ k, sources.XStructure (Spacetime.embeddingFamily X.ambient.base Y.ambient.base k) :=
    fun k => Bool.rec X.ambient.fiber Y.ambient.fiber k
  let _ := Spacetime.embeddingIncl_mono i j hi hj
  obtain ⟨z,t,ht⟩ := FullDescent.glued_square (F := sources.value) (f := Spacetime.embeddingIncl i j)
    hs (Spacetime.embedding_cover i j hc) v S.ambient.fiber p.arrow.fiber q.arrow.fiber
  exact ⟨z,⟨i,t false⟩,⟨j,t true⟩,rfl,rfl,ht⟩

/-- Glue subsets contained in two parts of an open cover. The overlap
of the subsets must equal the specified common boundary. -/
theorem glue_span (p : S ⟶ X) (q : S ⟶ Y) {B : Spacetime.{u} smoothModel}
    (i : X.ambient.base ⟶ B) (j : Y.ambient.base ⟶ B)
    (hi : Function.Injective i.toFun) (hj : Function.Injective j.toFun)
    (hc : ∀ x, x ∈ Set.range i.toFun ∨ x ∈ Set.range j.toFun)
    (hs : IsPullback p.arrow.base q.arrow.base i j)
    (hp : Function.Injective p.arrow.base.toFun)
    (hX : IsCompact X.carrier) (hY : IsCompact Y.carrier)
    (hm : (p.arrow.base ≫ i).toFun '' S.carrier =
      i.toFun '' X.carrier ∩ j.toFun '' Y.carrier) :
    ∃ (z : sources.XStructure B) (a : X ⟶ onSet (sources.withStructure B z)
        (i.toFun '' X.carrier ∪ j.toFun '' Y.carrier))
      (b : Y ⟶ onSet (sources.withStructure B z) (i.toFun '' X.carrier ∪ j.toFun '' Y.carrier)),
      a.arrow.base = i ∧ b.arrow.base = j ∧
      descentLevel.Square ((germs sources).map p) ((germs sources).map q) ((germs sources).map a)
        ((germs sources).map b) := by
  obtain ⟨z,a,b,rfl,rfl,e⟩ := glue_ambient p q i j hi hj hc hs
  let K := a.base.toFun '' X.carrier
  let L := b.base.toFun '' Y.carrier
  let R := onSet (sources.withStructure B z) (K ∪ L)
  let l : X ⟶ R := ⟨a, fun x hx => Or.inl ⟨x,hx,rfl⟩⟩
  let r : Y ⟶ R := ⟨b, fun y hy => Or.inr ⟨y,hy,rfl⟩⟩
  exact ⟨z,l,r,rfl,rfl,gluingSquare_of_images p q l r (hom_ext e) hi hj hp rfl rfl rfl hm
    (union_square (M := R.ambient) (hX.image a.base.continuous) (hY.image b.base.continuous))⟩

end Wormholes.Source.SmoothStack.GermRep
