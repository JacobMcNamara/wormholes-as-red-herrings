module

public import Wormholes.GermRegionFacing
public import Wormholes.GermRegionCover

/-!
# Testing the two sides component by component

The images of the component maps need only cover the points of the
seam. Openness transfers the side condition to a neighborhood of
every point.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}


variable {f : D ⟶ A} {g : D ⟶ B}

theorem facing_of_cover (h : admissibility.LocallyOpen) {ι : Type*} {U : ι → Region admissibility}
    (a : ∀ j, U j ⟶ D) (ha : ∀ x : D.carrier, ∃ j y, point (a j) y = x)
    (hf : ∀ j, Facing (a j ≫ f) (a j ≫ g)) : Facing f g := by
  intro p q ep eq
  subst f g
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  obtain ⟨j,y,hy⟩ := ha ⟨x,hx⟩
  obtain ⟨r,er⟩ := presentation (a j)
  obtain ⟨u,eu,_,au⟩ := r.localMap y y.property
  have ex : u y = x := by
    apply Option.some.inj
    calc
      some (u y) = r.run y := eu.self_of_nhds.symm
      _ = some (point (mk r) y).val := point_mk r y
      _ = some x := by rw [er,hy]
  have hn := hf j
  rw [← er] at hn
  have he := hn (r.comp p) (r.comp q) rfl rfl
  rw [← ex]
  apply Eventually.filter_mono (h au.self_of_nhds)
  rw [eventually_map]
  filter_upwards [eventually_nhdsSet_iff_forall.mp he y y.property,eu] with z hz ez
  rw [r.hits_comp p ez,r.hits_comp q ez] at hz
  exact ⟨hz.1,fun a b => (r.hits_of_eq ez).mp (r.hits_of_mem (hz.2 a b))⟩

theorem facing_of_iso (h : admissibility.LocallyOpen) (i : C ≅ D)
    (hf : Facing (i.hom ≫ f) (i.hom ≫ g)) : Facing f g := by
  refine facing_of_cover h (U := fun _ : Unit => C) (fun _ => i.hom) ?_ (fun _ => hf)
  intro x
  refine ⟨(),point i.inv x,?_⟩
  rw [← point_comp,i.inv_hom_id,point_id]

end Wormholes.Spatial.Germ.Region
