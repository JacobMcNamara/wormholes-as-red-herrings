module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Identifying neighborhoods of two slices

The underlying topological data for an isomorphism of germs of spacetime
(§3.1) are a homeomorphism of open neighborhoods carrying S onto T.
`Map S T` is such a representative and `EquivOn` identifies representatives
that agree near S. Smoothness, the arrow of time and the 𝓧-structure
enter separately.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

universe u v w r

structure Map {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (T : Set Y) where
  partialHomeomorph : OpenPartialHomeomorph X Y
  source : S ⊆ partialHomeomorph.source
  target : T ⊆ partialHomeomorph.target
  maps : Set.MapsTo partialHomeomorph S T
  back : Set.MapsTo partialHomeomorph.symm T S

namespace Map

variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type r}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
  {S : Set X} {T : Set Y} {U : Set Z} {V : Set W}

def refl (S : Set X) : Map S S where
  partialHomeomorph := OpenPartialHomeomorph.refl X
  source := Set.subset_univ S
  target := Set.subset_univ S
  maps _ h := h
  back _ h := h

def symm (f : Map S T) : Map T S where
  partialHomeomorph := f.partialHomeomorph.symm
  source := f.target
  target := f.source
  maps := f.back
  back := f.maps

/-- Composition in path order, first `f` and then `g`. -/
def trans (f : Map S T) (g : Map T U) : Map S U where
  partialHomeomorph := f.partialHomeomorph.trans g.partialHomeomorph
  source _ hx := ⟨f.source hx, g.source (f.maps hx)⟩
  target _ hz := ⟨g.target hz, f.target (g.back hz)⟩
  maps _ hx := g.maps (f.maps hx)
  back _ hz := f.back (g.back hz)

@[simp] theorem refl_partialHomeomorph (S : Set X) : (refl S).partialHomeomorph = OpenPartialHomeomorph.refl X := rfl

@[simp] theorem symm_partialHomeomorph (f : Map S T) : f.symm.partialHomeomorph = f.partialHomeomorph.symm := rfl

@[simp] theorem trans_partialHomeomorph (f : Map S T) (g : Map T U) :
    (f.trans g).partialHomeomorph = f.partialHomeomorph.trans g.partialHomeomorph := rfl

@[simp] theorem symm_symm (f : Map S T) : f.symm.symm = f := rfl

def EquivOn (f g : Map S T) : Prop :=
  ∀ x ∈ S, (f.partialHomeomorph : X → Y) =ᶠ[𝓝 x] (g.partialHomeomorph : X → Y)

theorem EquivOn.refl (f : Map S T) : f.EquivOn f := fun _ _ => EventuallyEq.rfl

theorem EquivOn.symm {f g : Map S T} (h : f.EquivOn g) : g.EquivOn f :=
  fun x hx => (h x hx).symm

theorem EquivOn.trans {f g k : Map S T} (h : f.EquivOn g) (h' : g.EquivOn k) :
    f.EquivOn k := fun x hx => (h x hx).trans (h' x hx)

theorem equivalence : Equivalence (EquivOn (S := S) (T := T)) :=
  ⟨EquivOn.refl, EquivOn.symm, EquivOn.trans⟩

theorem EquivOn.eqOn {f g : Map S T} (h : f.EquivOn g) : Set.EqOn f.partialHomeomorph g.partialHomeomorph S :=
  fun x hx => (h x hx).eq_of_nhds

/-- At a marked target point, pull the agreement neighborhood back along
the first inverse. Inside it the second inverse must give the same point. -/
theorem symm_congr {f g : Map S T} (h : f.EquivOn g) : f.symm.EquivOn g.symm := by
  intro y hy
  have hx := f.back hy
  have hf := (f.partialHomeomorph.continuousAt_symm (f.target hy)).tendsto
  filter_upwards [hf.eventually (h _ hx),
    hf.eventually (g.partialHomeomorph.open_source.eventually_mem (g.source hx)),
    f.partialHomeomorph.eventually_right_inverse (f.target hy)] with z he hm hz
  exact (g.partialHomeomorph.left_inv hm).symm.trans (congrArg g.partialHomeomorph.symm (he.symm.trans hz))

theorem trans_congr {f f' : Map S T} {g g' : Map T U}
    (hf : f.EquivOn f') (hg : g.EquivOn g') : (f.trans g).EquivOn (f'.trans g') := by
  intro x hx
  filter_upwards [hf x hx,
    (f.partialHomeomorph.continuousAt (f.source hx)).tendsto.eventually (hg _ (f.maps hx))] with y hy h
  exact h.trans (congrArg g'.partialHomeomorph hy)

theorem trans_assoc (f : Map S T) (g : Map T U) (k : Map U V) :
    ((f.trans g).trans k).EquivOn (f.trans (g.trans k)) :=
  fun _ _ => EventuallyEq.rfl

theorem refl_trans (f : Map S T) : ((refl S).trans f).EquivOn f :=
  fun _ _ => EventuallyEq.rfl

theorem trans_refl (f : Map S T) : (f.trans (refl T)).EquivOn f :=
  fun _ _ => EventuallyEq.rfl

theorem self_trans_symm (f : Map S T) : (f.trans f.symm).EquivOn (refl S) :=
  fun _ hx => f.partialHomeomorph.eventually_left_inverse (f.source hx)

theorem symm_trans_self (f : Map S T) : (f.symm.trans f).EquivOn (refl T) :=
  fun _ hy => f.partialHomeomorph.eventually_right_inverse (f.target hy)

end Map

end Wormholes.Spatial.Germ
