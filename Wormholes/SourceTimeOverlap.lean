module

public import Wormholes.SourceTimeChart
public import Wormholes.SourceOpenEmbedding

/-!
# Domains of definition of the time translations and their overlaps
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime.ProductTimeCoordinate

open CategoryTheory TopologicalSpace

universe u v h b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {M U : Spacetime.{u} smoothModel} {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]
  (timeCoordinate : ProductTimeCoordinate M SpatialFactor) (i : U ⟶ M) (hi : Function.Injective i.toFun) (t : ℝ)

def domain : Opens U.space :=
  ⟨(i ≫ timeCoordinate.timeTranslation t).toFun ⁻¹' Set.range i.toFun,
    (open_range i).preimage (i ≫ timeCoordinate.timeTranslation t).continuous⟩

def translateOnOverlap : U.openPart (timeCoordinate.domain i t) ⟶ U :=
  (lift_of_range i hi (U.incl (timeCoordinate.domain i t) ≫ i ≫ timeCoordinate.timeTranslation t)
    (fun x => x.property)).choose

@[reassoc] theorem translateOnOverlap_base :
    timeCoordinate.translateOnOverlap i hi t ≫ i = U.incl (timeCoordinate.domain i t) ≫ i ≫
      timeCoordinate.timeTranslation t :=
  (lift_of_range i hi (U.incl (timeCoordinate.domain i t) ≫ i ≫ timeCoordinate.timeTranslation t)
    (fun x => x.property)).choose_spec

theorem factor {Y : Spacetime.{u} smoothModel} (p q : Y ⟶ U) (h : p ≫ i ≫ timeCoordinate.timeTranslation t =
    q ≫ i) :
    ∃ l : Y ⟶ U.openPart (timeCoordinate.domain i t),
      l ≫ U.incl (timeCoordinate.domain i t) = p ∧ l ≫ timeCoordinate.translateOnOverlap i hi t = q := by
  have hp (x : Y.space) : p x ∈ timeCoordinate.domain i t :=
    ⟨q x,congrArg (fun f : Y ⟶ M => f x) h.symm⟩
  let _ := mono_of_injective i hi
  refine ⟨openLiftTo (timeCoordinate.domain i t) p hp,rfl,(cancel_mono i).mp ?_⟩
  rw [Category.assoc, translateOnOverlap_base, ← Category.assoc, openLiftTo_incl, h]

theorem translateOnOverlap_pullback :
    IsPullback (U.incl (timeCoordinate.domain i t)) (timeCoordinate.translateOnOverlap i hi t)
      (i ≫ timeCoordinate.timeTranslation t) i := by
  let lift (s : Limits.PullbackCone (i ≫ timeCoordinate.timeTranslation t) i) :=
    timeCoordinate.factor i hi t s.fst s.snd s.condition
  exact IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk (timeCoordinate.translateOnOverlap_base i hi
    t).symm
    (fun s => (lift s).choose) (fun s => (lift s).choose_spec.1)
    (fun s => (lift s).choose_spec.2) (fun s _ h _ =>
      (cancel_mono (U.incl (timeCoordinate.domain i t))).mp (h.trans (lift s).choose_spec.1.symm)))

theorem translateOnOverlap_reverse :
    timeCoordinate.translateOnOverlap i hi t ≫ i ≫ timeCoordinate.timeTranslation (-t) =
      U.incl (timeCoordinate.domain i t) ≫ i := by
  rw [← Category.assoc, translateOnOverlap_base, Category.assoc, Category.assoc, comp, neg_add_cancel,
    zero, Category.comp_id]

theorem translateOnOverlap_forward :
    timeCoordinate.translateOnOverlap i hi (-t) ≫ i ≫ timeCoordinate.timeTranslation t =
      U.incl (timeCoordinate.domain i (-t)) ≫ i := by
  rw [← Category.assoc, translateOnOverlap_base, Category.assoc, Category.assoc, comp, add_neg_cancel,
    zero, Category.comp_id]

def domainIso : U.openPart (timeCoordinate.domain i t) ≅ U.openPart (timeCoordinate.domain i (-t)) := by
  let a := timeCoordinate.factor i hi (-t) _ _ (timeCoordinate.translateOnOverlap_reverse i hi t)
  let b := timeCoordinate.factor i hi t _ _ (timeCoordinate.translateOnOverlap_forward i hi t)
  refine ⟨a.choose,b.choose,?_,?_⟩
  · apply (cancel_mono (U.incl (timeCoordinate.domain i t))).mp
    rw [Category.assoc,b.choose_spec.1,a.choose_spec.2,Category.id_comp]
  · apply (cancel_mono (U.incl (timeCoordinate.domain i (-t)))).mp
    rw [Category.assoc,a.choose_spec.1,b.choose_spec.2,Category.id_comp]

@[reassoc] theorem domainIso_hom_incl :
    (timeCoordinate.domainIso i hi t).hom ≫ U.incl (timeCoordinate.domain i (-t)) =
      timeCoordinate.translateOnOverlap i hi t :=
  (timeCoordinate.factor i hi (-t) _ _ (timeCoordinate.translateOnOverlap_reverse i hi t)).choose_spec.1

@[reassoc] theorem domainIso_hom_translateOnOverlap :
    (timeCoordinate.domainIso i hi t).hom ≫ timeCoordinate.translateOnOverlap i hi (-t) =
      U.incl (timeCoordinate.domain i t) :=
  (timeCoordinate.factor i hi (-t) _ _ (timeCoordinate.translateOnOverlap_reverse i hi t)).choose_spec.2

end Wormholes.Spatial.Germ.Spacetime.ProductTimeCoordinate
