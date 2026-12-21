module

public import Wormholes.GermArrow

/-!
# Restriction to the spatial slice

An isomorphism of germs of spacetime induces a homeomorphism of the
slices. Fixing the slice pointwise, as required of a Hermitian structure
in §3.2, means that this restriction is the identity. For the germ
itself to be the identity, the representative must agree with the
identity on a neighborhood of the slice.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {S : Set X} {T : Set Y} {U : Set Z}

namespace Map

/-- The homeomorphism S ≃ T induced by a representative. -/
def onSlice (f : Map S T) : S ≃ₜ T where
  toFun x := ⟨f.partialHomeomorph x.val, f.maps x.property⟩
  invFun y := ⟨f.partialHomeomorph.symm y.val, f.back y.property⟩
  left_inv x := Subtype.ext (f.partialHomeomorph.left_inv (f.source x.property))
  right_inv y := Subtype.ext (f.partialHomeomorph.right_inv (f.target y.property))
  continuous_toFun := (f.partialHomeomorph.continuousOn.mono f.source).domRestrict.subtype_mk _
  continuous_invFun := (f.partialHomeomorph.symm.continuousOn.mono f.target).domRestrict.subtype_mk _

@[simp] theorem onSlice_apply (f : Map S T) (x : S) :
    (f.onSlice x).val = f.partialHomeomorph x.val := rfl

@[simp] theorem onSlice_symm_apply (f : Map S T) (y : T) :
    (f.onSlice.symm y).val = f.partialHomeomorph.symm y.val := rfl

@[simp] theorem onSlice_refl (S : Set X) : (Map.refl S).onSlice = Homeomorph.refl S := by
  ext x
  rfl

@[simp] theorem onSlice_trans (f : Map S T) (g : Map T U) :
    (f.trans g).onSlice = f.onSlice.trans g.onSlice := by
  ext x
  rfl

@[simp] theorem onSlice_symm (f : Map S T) : f.symm.onSlice = f.onSlice.symm := by
  ext y
  rfl

theorem EquivOn.onSlice_eq {f g : Map S T} (h : f.EquivOn g) : f.onSlice = g.onSlice := by
  apply Homeomorph.ext
  intro x
  exact Subtype.ext (h.eqOn x.property)

theorem onSlice_eq_refl_iff (f : Map S S) :
    f.onSlice = Homeomorph.refl S ↔ Set.EqOn f.partialHomeomorph id S := by
  constructor
  · intro h x hx
    exact congrArg Subtype.val (congrArg (fun k : S ≃ₜ S => k ⟨x, hx⟩) h)
  · intro h
    apply Homeomorph.ext
    intro x
    exact Subtype.ext (h x.property)

end Map

namespace Arrow

/-- The induced homeomorphism is independent of the representative. -/
def onSlice (f : Arrow S T) : S ≃ₜ T :=
  Quotient.lift (s := Map.setoid S T) Map.onSlice (fun _ _ h => Map.EquivOn.onSlice_eq h) f

@[simp] theorem onSlice_mk (f : Map S T) : (mk f).onSlice = f.onSlice := rfl

@[simp] theorem onSlice_mk_apply (f : Map S T) (x : S) :
    ((mk f).onSlice x).val = f.partialHomeomorph x.val := rfl

@[simp] theorem onSlice_mk_symm_apply (f : Map S T) (y : T) :
    ((mk f).onSlice.symm y).val = f.partialHomeomorph.symm y.val := rfl

@[simp] theorem onSlice_refl (S : Set X) : (Arrow.refl S).onSlice = Homeomorph.refl S :=
  Map.onSlice_refl S

@[simp] theorem onSlice_trans (f : Arrow S T) (g : Arrow T U) :
    (f.trans g).onSlice = f.onSlice.trans g.onSlice := by
  obtain ⟨f, rfl⟩ := f.exists_map
  obtain ⟨g, rfl⟩ := g.exists_map
  exact Map.onSlice_trans f g

@[simp] theorem onSlice_symm (f : Arrow S T) : f.symm.onSlice = f.onSlice.symm := by
  obtain ⟨f, rfl⟩ := f.exists_map
  exact Map.onSlice_symm f

/-- Fixing every point of the slice, while retaining the ambient germ. -/
def FixesSlice (f : Arrow S S) : Prop := f.onSlice = Homeomorph.refl S

theorem fixesSlice_iff (f : Arrow S S) : f.FixesSlice ↔ ∀ x : S, f.onSlice x = x :=
  ⟨fun h x => congrArg (fun k : S ≃ₜ S => k x) h,
    fun h => Homeomorph.ext h⟩

@[simp] theorem fixesSlice_mk_iff (f : Map S S) :
    (mk f).FixesSlice ↔ Set.EqOn f.partialHomeomorph id S := Map.onSlice_eq_refl_iff f

theorem fixesSlice_iff_exists_map (f : Arrow S S) :
    f.FixesSlice ↔ ∃ g : Map S S, mk g = f ∧ Set.EqOn g.partialHomeomorph id S := by
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := f.exists_map
    exact ⟨g, rfl, (fixesSlice_mk_iff g).mp h⟩
  · rintro ⟨g, rfl, hg⟩
    exact (fixesSlice_mk_iff g).mpr hg

theorem fixesSlice_iff_forall_map (f : Arrow S S) :
    f.FixesSlice ↔ ∀ g : Map S S, mk g = f → Set.EqOn g.partialHomeomorph id S := by
  constructor
  · rintro h g rfl
    exact (fixesSlice_mk_iff g).mp h
  · intro h
    obtain ⟨g, rfl⟩ := f.exists_map
    exact (fixesSlice_mk_iff g).mpr (h g rfl)

@[simp] theorem fixesSlice_refl (S : Set X) : (Arrow.refl S).FixesSlice := onSlice_refl S

theorem FixesSlice.trans {f g : Arrow S S} (hf : f.FixesSlice) (hg : g.FixesSlice) :
    (f.trans g).FixesSlice := by
  change (f.trans g).onSlice = Homeomorph.refl S
  rw [onSlice_trans, hf, hg]
  rfl

theorem FixesSlice.symm {f : Arrow S S} (hf : f.FixesSlice) : f.symm.FixesSlice := by
  change f.symm.onSlice = Homeomorph.refl S
  rw [onSlice_symm, hf]
  rfl

/-- A germ fixing the slice pointwise still carries the original ambient germ. -/
def SliceFixed (S : Set X) := {f : Arrow S S // f.FixesSlice}

/-- Identity as an ambient germ is the stronger neighborhood-agreement condition. -/
theorem mk_eq_refl_iff (f : Map S S) :
    mk f = Arrow.refl S ↔ ∀ x ∈ S, (f.partialHomeomorph : X → X) =ᶠ[𝓝 x] id := mk_eq

end Arrow
end Wormholes.Spatial.Germ
