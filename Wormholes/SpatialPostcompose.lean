module

public import Wormholes.GermBordismRep
public import Wormholes.SpatialBoundaryOps

/-!
# Postcomposition on bordisms with two boundary identifications

For N : X ⟶ A, postcomposition with u : A ⟶ B precomposes the
outgoing identification with u⁻¹. The region and the incoming
identification stay fixed. This determines the action on classes.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open Filter
open scoped Topology

open CategoryTheory TracePairingData
open Wormholes.Spatial.Germ

universe w u v z k

variable {Component : Type u} [Groupoid.{v} Component] {N : Type z} [Groupoid.{k} N]
  {Closed : Type*} [Star Closed]
  {reflection : ReflectionData Closed (Boundary.{w} Component)} {bordisms : TracePairingData reflection}
  {I O : N ⥤ Boundary.{w} Component}
  (charts : ∀ X Y, bordisms.Hom X Y ≃ BordismRep.Class I O X Y)
  {A B X Y : Boundary.{w} Component}

def postOfBoundaryIsos (u : ComponentwiseIso A B) (x : bordisms.Hom X A) : bordisms.Hom X B :=
  (charts X B).symm (BordismRep.post u (charts X A x))

theorem postOfBoundaryIsos_apply (u : ComponentwiseIso A B) (x : bordisms.Hom X A) :
    charts X B (postOfBoundaryIsos charts u x) = BordismRep.post u (charts X A x) :=
  (charts X B).apply_symm_apply _

theorem postOfBoundaryIsos_present (u : ComponentwiseIso A B) (p : BordismRep I O X A) :
    postOfBoundaryIsos charts u ((charts X A).symm p.present) =
      (charts X B).symm (BordismRep.present ⟨p.representative,p.incomingIso,inv (show A ⟶ B from u) ≫
        p.outgoingIso⟩) := by
  rw [postOfBoundaryIsos, Equiv.apply_symm_apply, BordismRep.post_present]

theorem postOfBoundaryIsos_id (x : bordisms.Hom X A) : postOfBoundaryIsos charts (ident A) x = x := by
  apply (charts X A).injective
  rw [postOfBoundaryIsos_apply]
  exact BordismRep.post_id _

theorem postOfBoundaryIsos_comp (u : ComponentwiseIso A B) (v : ComponentwiseIso B Y) (x : bordisms.Hom X A) :
    postOfBoundaryIsos charts (comp v u) x = postOfBoundaryIsos charts v (postOfBoundaryIsos charts u x) := by
  apply (charts X Y).injective
  rw [postOfBoundaryIsos_apply, postOfBoundaryIsos_apply, postOfBoundaryIsos_apply, BordismRep.post_comp]
  rfl

theorem postOfBoundaryIsos_fixed (u : ComponentwiseIso A A) (p : BordismRep I O X A) :
    postOfBoundaryIsos charts u ((charts X A).symm p.present) = (charts X A).symm p.present ↔
    ∃ f : p.representative ⟶ p.representative, I.map f = 𝟙 _ ∧ p.outgoingIso ≫ O.map f ≫ inv p.outgoingIso =
      u := by
  rw [← (charts X A).injective.eq_iff, postOfBoundaryIsos_apply, Equiv.apply_symm_apply,
    BordismRep.post_fixed_iff]

variable [CommMonoid Closed] [TopologicalSpace Closed]
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  (kets : KetBordisms spatial disjointUnion cylinders) (he : spatial.empty = empty Component)
    (hs : disjointUnion.obj = sum)
  (θ : 𝟭 Component ≅ 𝟭 Component) (d : ∀ A, ComponentwiseIso A (kets.bar (kets.bar A)))

def operationsOfBoundaryIsos : BoundaryOps kets :=
  operations kets he hs (postOfBoundaryIsos charts) θ d

theorem operationsOfBoundaryIsos_post (u : ComponentwiseIso A B) (x : bordisms.Hom X A) :
    charts X B ((operationsOfBoundaryIsos charts kets he hs θ d).post u x) =
      BordismRep.post u (charts X A x) :=
  postOfBoundaryIsos_apply charts u x

def componentIsoActionOfBoundaryIsos : (operationsOfBoundaryIsos charts kets he hs θ d).FaithfulCarrier :=
  componentIsoAction kets he hs (postOfBoundaryIsos charts) θ d

end Wormholes.Spatial.Boundary
