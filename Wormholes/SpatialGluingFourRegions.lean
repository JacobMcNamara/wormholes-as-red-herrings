module

public import Wormholes.SpatialGluingAndUnion

/-!
# Gluing a chain of four regions

A map from the glued region is determined by four maps agreeing
along each of the three common boundaries.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {componentFunctor : Component ⥤ E} {A : Boundary.{w} Component} {M N Q S : E}

structure ChainCone (a : ComponentMaps componentFunctor A M) (b c : ComponentMaps componentFunctor A N)
    (d e : ComponentMaps componentFunctor A Q) (f : ComponentMaps componentFunctor A S) where
  apex : E
  firstMap : M ⟶ apex
  secondMap : N ⟶ apex
  thirdMap : Q ⟶ apex
  fourthMap : S ⟶ apex
  first : post componentFunctor a firstMap = post componentFunctor b secondMap
  middle : post componentFunctor c secondMap = post componentFunctor d thirdMap
  last : post componentFunctor e thirdMap = post componentFunctor f fourthMap
  universal : ∀ {T : E} (p : M ⟶ T) (q : N ⟶ T) (r : Q ⟶ T) (s : S ⟶ T),
    post componentFunctor a p = post componentFunctor b q → post componentFunctor c q =
      post componentFunctor d r → post componentFunctor e r = post componentFunctor f s →
      ∃! z : apex ⟶ T, firstMap ≫ z = p ∧ secondMap ≫ z = q ∧ thirdMap ≫ z = r ∧ fourthMap ≫ z = s

namespace ChainCone

variable {a : ComponentMaps componentFunctor A M} {b c : ComponentMaps componentFunctor A N}
  {d e : ComponentMaps componentFunctor A Q}
  {f : ComponentMaps componentFunctor A S}

theorem ext (x : ChainCone a b c d e f) {T : E} {p q : x.apex ⟶ T}
    (hi : x.firstMap ≫ p = x.firstMap ≫ q) (hj : x.secondMap ≫ p = x.secondMap ≫ q)
    (hk : x.thirdMap ≫ p = x.thirdMap ≫ q) (hl : x.fourthMap ≫ p = x.fourthMap ≫ q) : p = q := by
  apply (x.universal (x.firstMap ≫ q) (x.secondMap ≫ q) (x.thirdMap ≫ q) (x.fourthMap ≫ q) ?_ ?_ ?_).unique
    ⟨hi, hj, hk, hl⟩ ⟨rfl, rfl, rfl, rfl⟩
  · rw [post_comp, post_comp, x.first]
  · rw [post_comp, post_comp, x.middle]
  · rw [post_comp, post_comp, x.last]

theorem comparison (x y : ChainCone a b c d e f) :
    ∃ α : x.apex ≅ y.apex, x.firstMap ≫ α.hom = y.firstMap ∧ x.secondMap ≫ α.hom = y.secondMap ∧
      x.thirdMap ≫ α.hom = y.thirdMap ∧ x.fourthMap ≫ α.hom = y.fourthMap := by
  obtain ⟨p, ⟨pi, pj, pk, pl⟩, _⟩ := x.universal y.firstMap y.secondMap y.thirdMap y.fourthMap y.first
    y.middle y.last
  obtain ⟨q, ⟨qi, qj, qk, ql⟩, _⟩ := y.universal x.firstMap x.secondMap x.thirdMap x.fourthMap x.first
    x.middle x.last
  refine ⟨⟨p, q, ?_, ?_⟩, pi, pj, pk, pl⟩
  · apply x.ext <;> simp only [← Category.assoc, pi, pj, pk, pl, qi, qj, qk, ql, Category.comp_id]
  · apply y.ext <;> simp only [← Category.assoc, qi, qj, qk, ql, pi, pj, pk, pl, Category.comp_id]

end ChainCone

end Wormholes.Spatial.Germ.Outward
