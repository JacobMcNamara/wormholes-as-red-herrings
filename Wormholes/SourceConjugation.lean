module

public import Wormholes.SourceClosedUnion
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Conjugation on 𝓧-structures and on closed 𝓧-manifolds

The on-the-nose involution over the smooth site is specified separately
for each choice. This is only the ambient conjugation part of a unitary
structure. Its action on closed bordisms and its compatibility with
unions and gluing follow from equivalence and descent.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

/-- Conjugation preserves underlying manifolds and their maps. -/
structure Conjugation (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) where
  bar : sources.XManifold ⥤ sources.XManifold
  overBase : bar ⋙ Pseudofunctor.CoGrothendieck.forget sources.value =
    Pseudofunctor.CoGrothendieck.forget sources.value
  square : bar ⋙ bar = 𝟭 _

namespace Conjugation

variable (conjugation : sources.Conjugation)

theorem base (X : sources.XManifold) : (conjugation.bar.obj X).base = X.base :=
  Functor.congr_obj conjugation.overBase X

def reflection : sources.XManifold ≌ sources.XManifold :=
  CategoryTheory.Equivalence.mk conjugation.bar conjugation.bar (eqToIso conjugation.square.symm)
    (eqToIso conjugation.square)

theorem map_pushout {X Y Z W : sources.XManifold} {f : X ⟶ Y} {g : X ⟶ Z} {p : Y ⟶ W} {q : Z ⟶ W}
    (s : IsPushout f g p q) :
    IsPushout (conjugation.bar.map f) (conjugation.bar.map g) (conjugation.bar.map p) (conjugation.bar.map q) :=
  conjugation.reflection.functor.map_isPushout s

/-- The comparison preserves the two inclusions in their specified order. -/
def union (X Y : sources.XManifold) :
    conjugation.bar.obj (sumCone X Y).apex ≅ (sumCone (conjugation.bar.obj X) (conjugation.bar.obj Y)).apex :=
  (Outward.UnionCone.transfer conjugation.reflection (sumCone X Y)).compare (sumCone (conjugation.bar.obj X)
    (conjugation.bar.obj Y))

def onPresentation (m : sources.ClosedXManifold) : sources.ClosedXManifold :=
  let X := conjugation.bar.obj (sources.underlying m)
  ⟨⟨X.base, by
    change CompactSpace (conjugation.bar.obj (sources.underlying m)).base.space
    rw [conjugation.base]
    exact m.1.property⟩, X.fiber⟩

theorem underlying_bar (m : sources.ClosedXManifold) :
    sources.underlying (conjugation.onPresentation m) = conjugation.bar.obj (sources.underlying m) := rfl

def onClasses : sources.ClosedIsoClass → sources.ClosedIsoClass :=
  Quotient.map (sa := sources.related) (sb := sources.related) conjugation.onPresentation
    (fun _ _ ⟨e⟩ => ⟨conjugation.bar.mapIso e⟩)

theorem onClasses_involutive : Function.Involutive conjugation.onClasses := by
  intro x
  obtain ⟨m, rfl⟩ := sources.exists_presentation x
  exact Quotient.sound (s := sources.related) (a := conjugation.onPresentation (conjugation.onPresentation m))
    (b := m)
    ⟨eqToIso (Functor.congr_obj conjugation.square (sources.underlying m))⟩

theorem onClasses_mul (closedClass₁ closedClass₂ : sources.ClosedIsoClass) :
    conjugation.onClasses (closedClass₁ * closedClass₂) = conjugation.onClasses closedClass₁ *
      conjugation.onClasses closedClass₂ := by
  obtain ⟨m, rfl⟩ := sources.exists_presentation closedClass₁
  obtain ⟨n, rfl⟩ := sources.exists_presentation closedClass₂
  exact Quotient.sound (s := sources.related) (a := conjugation.onPresentation (sources.sumPresentation m n))
    (b := sources.sumPresentation (conjugation.onPresentation m) (conjugation.onPresentation n))
    ⟨conjugation.union (sources.underlying m) (sources.underlying n)⟩

/-- Keep the choice explicit. Different bars need not give the same star. -/
def closedEquiv : sources.ClosedIsoClass ≃* sources.ClosedIsoClass where
  toFun := conjugation.onClasses
  invFun := conjugation.onClasses
  left_inv := conjugation.onClasses_involutive
  right_inv := conjugation.onClasses_involutive
  map_mul' := conjugation.onClasses_mul

theorem onClasses_one : conjugation.onClasses 1 = 1 := conjugation.closedEquiv.map_one

end Conjugation

end Wormholes.Source.SmoothStack
