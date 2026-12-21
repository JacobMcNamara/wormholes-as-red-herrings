module

public import Wormholes.RepresentationCoherence

/-!
# Concrete tensor structure on every unitary representation

Write the pure vectors for the transported product via the inverse
equivalence. The counit identifies each representation with its model.
This gives the ordinary completed Hilbert tensor product, with diagonal
action and the symmetry determined by the central involution.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti SuperHilbert

namespace Wormholes.RepresentationTensor

universe h
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  {z : Γ} {hz : z * z = 1}
  (L : C ≌ UnitaryRep.{h} Γ)
  (c : ∀ X, L.counitIso.inv.app X = dagger (L.counitIso.hom.app X))
  (d : RepresentationTensor L.functor z hz)

set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 60000

/-- Describes the actual unit, product, associator and braiding in the
transported category, including objects outside the literal image of L. -/
def onRepresentations :
    letI := Monoidal.transport L
    letI := WStar.UnitaryTransport.symmetric L
    RepresentationTensor (𝟭 (UnitaryRep.{h} Γ)) z hz := by
  letI := Monoidal.transport L
  letI := WStar.UnitaryTransport.symmetric L
  exact {
    central := d.central
    unit := d.unit
    pair := modelPair L c d
    trivial := d.trivial
    diagonal := fun _ _ => modelPair_diagonal L c d
    natural := fun f g => modelPair_natural L c d f g
    left := fun X x => by
      have h := modelPair_left L c d (X := X) x
      rw [toModel_apply] at h
      exact h
    right := fun X x => by
      have h := modelPair_right L c d (X := X) x
      rw [toModel_apply] at h
      exact h
    assoc := fun _ _ _ => modelPair_assoc L c d
    swap := fun _ _ => modelPair_swap L c d }

/-- The unitary structure map of the forward functor agrees with the
specified tensorator on the dense family of simple tensors. -/
theorem forward_pure (A B : C) (x : (L.functor.obj A).space) (y : (L.functor.obj B).space) :
    letI := Monoidal.transport L
    letI := WStar.UnitaryTransport.symmetric L
    letI := WStar.UnitaryTransport.forward L
    (μ L.functor A B).val
        (((onRepresentations L c d).pair (L.functor.obj A) (L.functor.obj B)).pure x y) =
      (d.pair A B).pure x y := by
  let := Monoidal.transport L
  let := WStar.UnitaryTransport.symmetric L
  let := WStar.UnitaryTransport.forward L
  rw [WStar.UnitaryTransport.forward_tensor L]
  exact modelPair_forward L c d A B x y

end Wormholes.RepresentationTensor
