module

public import Wormholes.SourceCompatibleLocalMaps

/-!
# Restricting an identification of 𝓧-structures on an overlap
-/

@[expose] public section

namespace Wormholes.Source.Indexed

open CategoryTheory Opposite CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe v u v' u'
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}

theorem pull_legs {Y O A B : C} (x : F.obj (.mk (op A))) (y : F.obj (.mk (op B)))
    (p : O ⟶ A) (q : O ⟶ B)
    (u : (F.map p.op.toLoc).toFunctor.obj x ⟶ (F.map q.op.toLoc).toFunctor.obj y)
    (g : Y ⟶ O) (p' : Y ⟶ A) (q' : Y ⟶ B) (hp : g ≫ p = p') (hq : g ≫ q = q') :
    ∃ l : (.mk Y ((F.map p'.op.toLoc).toFunctor.obj x) : F.CoGrothendieck) ⟶
        (.mk O ((F.map p.op.toLoc).toFunctor.obj x) : F.CoGrothendieck),
      l ≫ Binary.leg (F := F) p (𝟙 ((F.map p.op.toLoc).toFunctor.obj x)) =
        Binary.leg (F := F) p' (𝟙 ((F.map p'.op.toLoc).toFunctor.obj x)) ∧
      l ≫ Binary.leg (F := F) q u =
        Binary.leg (F := F) q' (pullHom u g p' q' hp hq) := by
  let w := (F.map p.op.toLoc).toFunctor.obj x
  let w' := (F.map p'.op.toLoc).toFunctor.obj x
  let M := F.mapComp' p.op.toLoc g.op.toLoc p'.op.toLoc (by rw [← hp]; rfl)
  let t : w' ⟶ (F.map g.op.toLoc).toFunctor.obj w := M.hom.toNatTrans.app x
  refine ⟨Binary.leg (F := F) g t,?_,?_⟩
  · erw [Binary.comp_over g p p' hp w' w x t (𝟙 w)]
    apply congrArg (homOver (F := F) (X := .mk Y w') (Y := .mk A x) p')
    simp [t,M,← Cat.Hom₂.comp_app]
  · exact Binary.comp_over g q q' hq w' w y t u

end Wormholes.Source.Indexed
