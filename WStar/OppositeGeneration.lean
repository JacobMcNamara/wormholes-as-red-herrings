module

public import WStar.Generation
public import WStar.OppositeCategory

/-!
# Passing generating resolutions to the linear opposite

In a dagger category the coisometric projections of an orthogonal sum
become isometric inclusions in the opposite category.
-/

@[expose] public section

open CategoryTheory TauCeti
open scoped WStar.OppositeCategory

namespace WStar

universe w

variable {A C : Type*} [Category* A] [Category* C] [Preadditive C] [DaggerCategory C]

theorem IsOrthogonalSum.op {K : Type*} {X : K → C} {Y : C} {u : ∀ i, X i ⟶ Y}
    (h : IsOrthogonalSum u) : IsOrthogonalSum (fun i => (dagger (u i)).op) where
  isometry i := by
    apply Quiver.Hom.unop_inj
    change dagger (dagger (u i)) ≫ dagger (u i) = 𝟙 _
    rw [dagger_dagger, h.isometry]
  orthogonal {i j} hij := by
    apply Quiver.Hom.unop_inj
    change dagger (dagger (u j)) ≫ dagger (u i) = 0
    rw [dagger_dagger, h.orthogonal hij.symm]
  hom_ext {Z f g} e := by
    apply Quiver.Hom.unop_inj
    apply dagger_inj.mp
    apply h.hom_ext
    intro i
    have a : f.unop ≫ dagger (u i) = g.unop ≫ dagger (u i) :=
      congrArg Quiver.Hom.unop (e i)
    simpa only [dagger_comp, dagger_dagger] using congrArg dagger a

variable {I : A ⥤ C}

theorem Generates.op (h : Generates.{w} I) : Generates.{w} I.op := by
  intro X
  obtain ⟨d⟩ := h X.unop
  refine ⟨{
    Index := d.Index
    label := fun i => Opposite.op (d.label i)
    sum := Opposite.op d.sum
    inclusion := fun i => (dagger (d.inclusion i)).op
    hu := d.hu.op
    isometry := (dagger d.isometry).op
    hr := ?_ }⟩
  apply Quiver.Hom.unop_inj
  change dagger (dagger d.isometry) ≫ dagger d.isometry = 𝟙 _
  rw [dagger_dagger, d.hr]

end WStar
