module

public import Wormholes.GermRegionCategory
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Points of a compact region and their images

The image of a point is independent of the representative of a germ
and respects composition. We use this to say that the images of the
components cover a common boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}


theorem Rep.exists_point (p : Rep A B) (x : A.carrier) :
    ∃ y : B.carrier, p.run x = some y.val := by
  obtain ⟨f,e,h,_⟩ := p.localMap x x.property
  exact ⟨⟨f x,h⟩,e.self_of_nhds⟩

def Rep.point (p : Rep A B) (x : A.carrier) : B.carrier := (p.exists_point x).choose

theorem Rep.run_point (p : Rep A B) (x : A.carrier) :
    p.run x = some (p.point x).val := (p.exists_point x).choose_spec

theorem Rep.point_congr {p q : Rep A B} (e : p.Agree q) : p.point = q.point := by
  funext x
  apply Subtype.ext
  apply Option.some.inj
  rw [← p.run_point, ← q.run_point]
  exact (e x x.property).self_of_nhds

def point (f : A ⟶ B) : A.carrier → B.carrier :=
  Quotient.lift Rep.point (fun _ _ h => Rep.point_congr h) f

theorem point_mk (p : Rep A B) (x : A.carrier) :
    p.run x = some (point (mk p) x).val := p.run_point x

@[simp] theorem point_id (x : A.carrier) : point (𝟙 A) x = x :=
  Subtype.ext (Option.some.inj (point_mk (Rep.ident A) x).symm)

@[simp] theorem point_comp (f : A ⟶ B) (g : B ⟶ C) (x : A.carrier) :
    point (f ≫ g) x = point g (point f x) := by
  obtain ⟨p,rfl⟩ := presentation f
  obtain ⟨q,rfl⟩ := presentation g
  apply Subtype.ext
  apply Option.some.inj
  rw [mk_comp, ← point_mk, ← point_mk]
  change (p.run x).bind q.run = _
  rw [point_mk]
  rfl

def supports (admissibility : Rule X) : Region admissibility ⥤ Type u where
  obj A := A.carrier
  map f := ↾(point f)
  map_id _ := ConcreteCategory.hom_ext _ _ point_id
  map_comp f g := ConcreteCategory.hom_ext _ _ (point_comp f g)

end Wormholes.Spatial.Germ.Region
