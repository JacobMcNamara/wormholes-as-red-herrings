module

public import Wormholes.SourceModuli
public import Wormholes.SourceSum
public import Wormholes.SpatialUnionEquivalence
public import Wormholes.SpatialGluingIso

/-!
# Disjoint union of classes of closed 𝓧-manifolds

The stack supplies an 𝓧-structure on the actual disjoint union. Its coproduct
property makes this operation independent of the presentations. All
monoid laws follow from 𝓧-isomorphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory CategoryTheory.Limits Wormholes.Spatial.Germ Outward

universe u v h v' u'

section Coproducts

variable {C : Type*} [Category C] {X Y Z : C}

private def emptyLeft (h : IsInitial X) (Y : C) : UnionCone X Y where
  apex := Y
  leftMap := h.to Y
  rightMap := 𝟙 Y
  universal _ g := ⟨g, ⟨h.hom_ext _ _, Category.id_comp _⟩,
    fun _ e => (Category.id_comp _).symm.trans e.2⟩

private def swapCone (p : UnionCone X Y) : UnionCone Y X where
  apex := p.apex
  leftMap := p.rightMap
  rightMap := p.leftMap
  universal := by
    intro T f g
    obtain ⟨z, hz, hu⟩ := p.universal g f
    exact ⟨z, hz.symm, fun w hw => hu w hw.symm⟩

/-- Regard a left-associated coproduct as a coproduct of the first
object and the union of the other two. -/
private def shiftCone (p : UnionCone X Y) (q : UnionCone Y Z) (r : UnionCone p.apex Z) :
    UnionCone X q.apex where
  apex := r.apex
  leftMap := p.leftMap ≫ r.leftMap
  rightMap := q.desc (p.rightMap ≫ r.leftMap) r.rightMap
  universal := by
    intro T f g
    obtain ⟨m, ⟨ml, mr⟩, _⟩ := p.universal f (q.leftMap ≫ g)
    obtain ⟨n, ⟨nl, nr⟩, _⟩ := r.universal m (q.rightMap ≫ g)
    refine ⟨n, ⟨by rw [Category.assoc, nl, ml], ?_⟩, ?_⟩
    · apply q.ext
      · rw [← Category.assoc, q.desc_left, Category.assoc, nl, mr]
      · rw [← Category.assoc, q.desc_right, nr]
    · rintro k ⟨hl, hr⟩
      apply r.ext
      · rw [nl]
        apply p.ext
        · rw [← Category.assoc, hl, ml]
        · rw [mr, ← hr, ← Category.assoc q.leftMap, q.desc_left, Category.assoc]
      · rw [nr, ← hr, ← Category.assoc q.rightMap, q.desc_right]

end Coproducts

variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel)

def emptyPresentation : sources.ClosedXManifold :=
  ⟨⟨Spacetime.empty smoothModel, inferInstanceAs (CompactSpace (ULift.{u} Empty))⟩,
    (FullDescent.emptyTotal sources.value).fiber⟩

def sumPresentation (m n : sources.ClosedXManifold) : sources.ClosedXManifold :=
  ⟨⟨Spacetime.sum m.1.val n.1.val, by
      let _ := m.1.property
      let _ := n.1.property
      exact inferInstanceAs (CompactSpace (m.1.val.space ⊕ n.1.val.space))⟩,
    (sumCone (sources.underlying m) (sources.underlying n)).apex.fiber⟩

theorem underlying_sumPresentation (m n : sources.ClosedXManifold) :
    sources.underlying (sources.sumPresentation m n) = (sumCone (sources.underlying m)
      (sources.underlying n)).apex := rfl

theorem underlying_emptyPresentation : sources.underlying sources.emptyPresentation =
    FullDescent.emptyTotal sources.value := rfl

def classesMul : sources.ClosedIsoClass → sources.ClosedIsoClass → sources.ClosedIsoClass :=
  Quotient.map₂ (sa := sources.related) (sb := sources.related) (sc := sources.related) sources.sumPresentation
    (by
      rintro m m' ⟨e⟩ n n' ⟨f⟩
      exact ⟨(sumCone (sources.underlying m) (sources.underlying n)).compare
        ((sumCone (sources.underlying m') (sources.underlying n')).rebase e.symm f.symm)⟩)

theorem exists_presentation (closedClass₁ : sources.ClosedIsoClass) :
    ∃ m : sources.ClosedXManifold, sources.classOf m.1 m.2 = closedClass₁ :=
  Quotient.exists_rep (s := sources.related) closedClass₁

theorem classesMul_comm (closedClass₁ closedClass₂ : sources.ClosedIsoClass) :
    sources.classesMul closedClass₁ closedClass₂ = sources.classesMul closedClass₂ closedClass₁ := by
  obtain ⟨m, rfl⟩ := sources.exists_presentation closedClass₁
  obtain ⟨n, rfl⟩ := sources.exists_presentation closedClass₂
  exact Quotient.sound (s := sources.related) (a := sources.sumPresentation m n)
    (b := sources.sumPresentation n m)
    ⟨(sumCone (sources.underlying m) (sources.underlying n)).compare
      (swapCone (sumCone (sources.underlying n) (sources.underlying m)))⟩

theorem classesMul_assoc (closedClass₁ closedClass₂ closedClass₃ : sources.ClosedIsoClass) :
    sources.classesMul (sources.classesMul closedClass₁ closedClass₂) closedClass₃ =
      sources.classesMul closedClass₁ (sources.classesMul closedClass₂ closedClass₃) := by
  obtain ⟨m, rfl⟩ := sources.exists_presentation closedClass₁
  obtain ⟨n, rfl⟩ := sources.exists_presentation closedClass₂
  obtain ⟨o, rfl⟩ := sources.exists_presentation closedClass₃
  let p := sumCone (sources.underlying m) (sources.underlying n)
  let q := sumCone (sources.underlying n) (sources.underlying o)
  exact Quotient.sound (s := sources.related) (a := sources.sumPresentation (sources.sumPresentation m n) o)
    (b := sources.sumPresentation m (sources.sumPresentation n o))
    ⟨(shiftCone p q (sumCone p.apex (sources.underlying o))).compare
      (sumCone (sources.underlying m) q.apex)⟩

theorem classesMul_empty (closedClass₁ : sources.ClosedIsoClass) :
    sources.classesMul (Quotient.mk sources.related sources.emptyPresentation) closedClass₁ = closedClass₁ := by
  obtain ⟨m, rfl⟩ := sources.exists_presentation closedClass₁
  exact Quotient.sound (s := sources.related) (a := sources.sumPresentation sources.emptyPresentation m) (b := m)
    ⟨(sumCone (FullDescent.emptyTotal sources.value) (sources.underlying m)).compare
      (emptyLeft (FullDescent.emptyTotalInitial sources.value) _)⟩

instance classesCommMonoid : CommMonoid sources.ClosedIsoClass where
  one := Quotient.mk sources.related sources.emptyPresentation
  mul := sources.classesMul
  mul_assoc := sources.classesMul_assoc
  mul_comm := sources.classesMul_comm
  one_mul := sources.classesMul_empty
  mul_one x := (sources.classesMul_comm x _).trans (sources.classesMul_empty x)

theorem classOf_mul (m n : sources.ClosedXManifold) :
    sources.classOf m.1 m.2 * sources.classOf n.1 n.2 =
      sources.classOf (sources.sumPresentation m n).1 (sources.sumPresentation m n).2 := rfl

theorem classOf_eq_mul_iff (p m n : sources.ClosedXManifold) :
    sources.classOf p.1 p.2 = sources.classOf m.1 m.2 * sources.classOf n.1 n.2 ↔
      Nonempty (sources.underlying p ≅ (sumCone (sources.underlying m) (sources.underlying n)).apex) :=
  Quotient.eq (r := sources.related) (x := p) (y := sources.sumPresentation m n)

theorem classOf_eq_one_iff (m : sources.ClosedXManifold) :
    sources.classOf m.1 m.2 = 1 ↔ Nonempty (sources.underlying m ≅ FullDescent.emptyTotal sources.value) :=
  Quotient.eq (r := sources.related) (x := m) (y := sources.emptyPresentation)

end Wormholes.Source.SmoothStack
