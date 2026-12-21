module

public import Wormholes.SpatialConjugateBoundaryMaps
public import Wormholes.SpatialGluing

/-!
# Conjugation commutes with composition of bordisms

Conjugate a region and each boundary map. The comparison with
the conjugate of the boundary identifies the resulting components.
Conjugation preserves the pushout used for composition.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

universe i j
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {M N Q S : E}

open ComponentMaps

variable {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar)}
  {forgetArrow : ForgetArrowOfTime hermitianData componentFunctor} {K : E ≌ E}
    {δ : hermitianData.bar ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor}

local notation "γ" => ComponentMaps.conjugate K hermitianData.bar componentFunctor δ

namespace Realization

variable {regionData : Realization boundaryFunctor componentFunctor}

def RespectsConjugation (regionData : Realization boundaryFunctor componentFunctor) (regionConjugation :
    RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar))
    (K : E ≌ E) (δ : hermitianData.bar ⋙ componentFunctor ≅ componentFunctor ⋙ K.functor) : Prop :=
  ∀ X : RegionIndex, ∃ i : regionData.region.obj (regionConjugation.functor.obj X) ≅ K.functor.obj
    (regionData.region.obj X),
    post componentFunctor (pull componentFunctor (regionConjugation.boundaryComparison.hom.app X)
      (regionData.boundaryMaps (regionConjugation.functor.obj X))) i.hom =
      ComponentMaps.conjugate K hermitianData.bar componentFunctor δ (regionData.boundaryMaps X)

theorem RespectsConjugation.conj (h : regionData.RespectsConjugation regionConjugation K δ)
    {f : OutgoingIsoClass boundaryFunctor A} {a : ComponentMaps componentFunctor A M}
    (hf : regionData.RepresentsOutgoing f a) : regionData.RepresentsOutgoing (regionConjugation.conj f)
      (γ a) := by
  obtain ⟨X,c,j,rfl,rfl⟩ := hf
  obtain ⟨i,hi⟩ := h X
  refine ⟨regionConjugation.functor.obj X,(Boundary.map hermitianData.bar).map c ≫
    regionConjugation.boundaryComparison.hom.app X,
    i ≪≫ K.functor.mapIso j,rfl,?_⟩
  change post componentFunctor _ (i.hom ≫ K.functor.map j.hom) = _
  rw [post_comp, pull_comp, post_pull, hi, conjugate_pull, post_conjugate]

theorem RespectsConjugation.bar (h : regionData.RespectsConjugation regionConjugation K δ)
    (hj : forgetArrow.BarSquare hermitianLaws K δ)
    {f : BordismIsoClass boundaryFunctor hermitianData A B} {a : ComponentMaps componentFunctor A M}
      {d : ComponentMaps componentFunctor B M}
    (hf : regionData.Represents forgetArrow f a d) : regionData.Represents forgetArrow (Outward.bar
      hermitianData hermitianLaws regionConjugation f) (γ a) (γ d) :=
  (h.conj hf).relabelBoundary _ _ (hj.join a d)

theorem ClosedUnderGluing.conjugate (h : regionData.ClosedUnderGluing forgetArrow)
    (hm : regionData.RespectsConjugation regionConjugation K δ) (hj : forgetArrow.BarSquare hermitianLaws K δ)
    (g : BordismIsoClass boundaryFunctor hermitianData B X) (f : BordismIsoClass boundaryFunctor hermitianData
      A B) :
    bar hermitianData hermitianLaws regionConjugation (h.compose g f) = h.compose (bar hermitianData
      hermitianLaws regionConjugation g) (bar hermitianData hermitianLaws regionConjugation f) := by
  obtain ⟨M,N,a,y,c,d,p,hf,hg,hz⟩ := h.isComposite g f
  symm
  apply h.compose_eq_iff.mpr
  refine ⟨_,_,_,_,_,_,p.transfer K hermitianData.bar componentFunctor δ,hm.bar hj hf,hm.bar hj hg,?_⟩
  have hf' := hm.bar hj hz
  rw [← post_conjugate, ← post_conjugate] at hf'
  exact hf'

end Realization

end Wormholes.Spatial.Germ.Outward
