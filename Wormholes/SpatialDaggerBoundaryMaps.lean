module

public import Wormholes.SpatialGluingConjugation
public import Wormholes.SpatialKetComposition

/-!
# Boundary maps for N† in (3.17)

Conjugate the region of N : A ⟶ B and interchange its two ends.
Use ρ_B and ρ_A to identify the incoming and outgoing boundaries
of the resulting bordism B ⟶ A.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps

universe w u v e h i j
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B : Boundary.{w} Component} {M N T : E}
  {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)}
  {forgetArrow : ForgetArrowOfTime hermitianData componentFunctor} {K : E ≌ E}
    {δ : hermitianData.bar ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor}
  {regionData : Realization boundaryFunctor componentFunctor}

def daggerLeg (forgetArrow : ForgetArrowOfTime hermitianData componentFunctor) (K : E ≌ E)
    (δ : hermitianData.bar ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor)
    (a : ComponentMaps componentFunctor A M) : ComponentMaps componentFunctor A (K.functor.obj M) :=
  pull componentFunctor (hermitianData.rhoAt rfl A) (forgetArrow.incoming (ComponentMaps.conjugate K
    hermitianData.bar componentFunctor δ a))

theorem daggerLeg_post (a : ComponentMaps componentFunctor A M) (f : M ⟶ T) :
    post componentFunctor (daggerLeg forgetArrow K δ a) (K.functor.map f) = daggerLeg forgetArrow K δ
      (post componentFunctor a f) := by
  rw [daggerLeg,post_pull,forgetArrow.post_incoming,post_conjugate]
  rfl

theorem Realization.RespectsConjugation.dagger_boundaryMaps (h : regionData.RespectsConjugation
    regionConjugation K δ) (hj : forgetArrow.BarSquare hermitianLaws K δ)
    {x : BordismIsoClass boundaryFunctor hermitianData A B} {a : ComponentMaps componentFunctor A M}
      {d : ComponentMaps componentFunctor B M} (hx : regionData.Represents forgetArrow x a d) :
    regionData.Represents forgetArrow (dagger hermitianData hermitianLaws regionConjugation x)
      (daggerLeg forgetArrow K δ d) (daggerLeg forgetArrow K δ a) := by
  rw [dagger,← outgoing_incoming]
  have ha (U : Boundary.{w} Component) (y : ComponentMaps componentFunctor U M) :
      pull componentFunctor (Groupoid.inv (hermitianData.rhoAt rfl U)) (daggerLeg forgetArrow K δ y) =
        forgetArrow.incoming (ComponentMaps.conjugate K hermitianData.bar componentFunctor δ y) := by
    rw [daggerLeg,← pull_comp,Groupoid.inv_comp,pull_id]
  exact ((h.bar hj hx).reversed.relabelIncoming _ _ (ha B d)).relabelOutgoing _ _ (ha A a)

end Wormholes.Spatial.Germ.Outward
