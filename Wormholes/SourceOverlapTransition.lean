module

public import Wormholes.SourceOverlap
public import Wormholes.SourceOverlapRestriction

/-!
# Transition maps from local identifications of 𝓧-structures
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Indexed

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck
open Pseudofunctor.LocallyDiscreteOpToCat

universe u v v' u' w
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}
  {I : Type w} {S : C} {X : I → C} {f : ∀ i, X i ⟶ S}

namespace Overlap
variable {x : ∀ i, F.obj (.mk (op (X i)))} (d : Overlap (F := F) f x)
  {O : C} {i j k : I} (p : O ⟶ X i) (q : O ⟶ X j)

theorem exists_comparison (h : p ≫ f i = q ≫ f j) :
    ∃! u : ((F.map p.op.toLoc).toFunctor.obj (x i)) ⟶ ((F.map q.op.toLoc).toFunctor.obj (x j)),
      d.rel i j (Binary.leg p (𝟙 ((F.map p.op.toLoc).toFunctor.obj (x i)))) (Binary.leg q u) := by
  let a := Binary.leg (F := F) p (𝟙 ((F.map p.op.toLoc).toFunctor.obj (x i)))
  obtain ⟨b,⟨hb,hr⟩,_⟩ := d.exists_lift i j a q h
  let Y : F.CoGrothendieck := .mk O ((F.map p.op.toLoc).toFunctor.obj (x i))
  let r := homOverEquiv (X := Y) (Y := piece (F := F) x j) q
  obtain ⟨u,hu⟩ := r.surjective ⟨b,hb⟩
  have he : Binary.leg (F := F) q u = b := congrArg Subtype.val hu
  refine ⟨u,by dsimp only; erw [he]; exact hr,?_⟩
  intro v hv
  apply r.injective
  apply Subtype.ext
  exact (d.unique hv hr (show q = b.base from hb.symm)).trans he.symm

def comparison (h : p ≫ f i = q ≫ f j) : ((F.map p.op.toLoc).toFunctor.obj (x i)) ⟶ ((F.map q.op.toLoc).toFunctor.obj (x j)) :=
  (d.exists_comparison p q h).choose

theorem related (h : p ≫ f i = q ≫ f j) :
    d.rel i j (Binary.leg p (𝟙 ((F.map p.op.toLoc).toFunctor.obj (x i)))) (Binary.leg q (d.comparison p q h)) :=
  (d.exists_comparison p q h).choose_spec.1

theorem comparison_id : d.comparison p p rfl = 𝟙 _ :=
  ((d.exists_comparison p p rfl).choose_spec.2 _ (d.refl _ _)).symm

theorem comparison_pull (h : p ≫ f i = q ≫ f j) {Y : C} (g : Y ⟶ O)
    (p' : Y ⟶ X i) (q' : Y ⟶ X j) (hp : g ≫ p = p') (hq : g ≫ q = q')
    (e : p' ≫ f i = q' ≫ f j) :
    pullHom (d.comparison p q h) g p' q' hp hq = d.comparison p' q' e := by
  apply (d.exists_comparison p' q' e).choose_spec.2
  obtain ⟨l,hl,hr⟩ := pull_legs (F := F) (x i) (x j) p q (d.comparison p q h) g p' q' hp hq
  rw [← hl,← hr]
  exact d.pre (d.related p q h) l

end Overlap
end Wormholes.Source.Indexed
