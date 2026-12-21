module

public import Wormholes.SpatialBordismBoundaryMaps
public import Wormholes.SpatialForgetArrowOfTime
public import Wormholes.SpatialStructuralBoundaryMaps

/-!
# The incoming and outgoing boundary identifications of N : A ⟶ B

Use the outgoing identification B ⊔ A^∨ ≅ ∂N from (3.10). The
components indexed by B carry their original arrows of time.
On the other components `forgetArrow.incoming` uses the identification of
the underlying germs of spacetime of A and A^∨.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

universe i j
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {M N Q S : E}

open ComponentMaps

namespace Realization

variable (regionData : Realization boundaryFunctor componentFunctor) (forgetArrow :
  ForgetArrowOfTime hermitianData componentFunctor)

/-- The boundary maps a and b represent x : A ⟶ B on M when b
together with a on A^∨ represents x with all components outgoing. -/
def Represents (x : BordismIsoClass boundaryFunctor hermitianData A B) (a : ComponentMaps componentFunctor A M)
    (b : ComponentMaps componentFunctor B M) : Prop :=
  regionData.RepresentsOutgoing x (join componentFunctor b (forgetArrow.incoming a))

theorem exists_bordismRepresentative (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    ∃ (M : E) (a : ComponentMaps componentFunctor A M) (b : ComponentMaps componentFunctor B M),
      regionData.Represents forgetArrow x a b := by
  obtain ⟨M,c,hc⟩ := regionData.exists_outgoingRepresentative x
  refine ⟨M,forgetArrow.outgoing (right componentFunctor c),left componentFunctor c,?_⟩
  rw [Represents, forgetArrow.in_out, join_split]
  exact hc

variable {regionData forgetArrow} {x y : BordismIsoClass boundaryFunctor hermitianData A B}
  {a : ComponentMaps componentFunctor A M} {b : ComponentMaps componentFunctor B M}

theorem Represents.transport (h : regionData.Represents forgetArrow x a b) (f : M ≅ N) :
    regionData.Represents forgetArrow x (post componentFunctor a f.hom) (post componentFunctor b f.hom) := by
  have hh := RepresentsOutgoing.transport h f
  rw [post_join, forgetArrow.post_incoming] at hh
  exact hh

theorem Represents.eq (h : regionData.Represents forgetArrow x a b) (k : regionData.Represents forgetArrow
    y a b) : x = y :=
  RepresentsOutgoing.eq h k

theorem Represents.iso (h : regionData.Represents forgetArrow x a b) {c : ComponentMaps componentFunctor A N}
    {d : ComponentMaps componentFunctor B N}
    (k : regionData.Represents forgetArrow y c d) (f : M ≅ N) (ha : post componentFunctor a f.hom = c)
    (hb : post componentFunctor b f.hom = d) : x = y := by
  have hh := h.transport f
  rw [ha, hb] at hh
  exact hh.eq k

theorem Represents.relabelOutgoing (h : regionData.Represents forgetArrow x a b) (v : B ⟶ Y)
    (d : ComponentMaps componentFunctor Y M) (hv : pull componentFunctor v d = b) :
    regionData.Represents forgetArrow (Outward.relabelOutgoing hermitianData v x) a d := by
  refine RepresentsOutgoing.relabelBoundary h _ _ ?_
  rw [pull_pair, pull_id, hv]

theorem Represents.relabelIncoming (h : regionData.Represents forgetArrow x a b) (u : A ⟶ X)
    (c : ComponentMaps componentFunctor X M) (hu : pull componentFunctor u c = a) :
    regionData.Represents forgetArrow (Outward.relabelIncoming hermitianData u x) c b := by
  refine RepresentsOutgoing.relabelBoundary h _ _ ?_
  rw [pull_pair, pull_id, ← forgetArrow.incoming_natural, hu]

theorem Represents.unit_in {x : BordismIsoClass boundaryFunctor hermitianData ((Boundary.empty Component).sum
    A) B}
    (h : regionData.Represents forgetArrow x (join componentFunctor (nil componentFunctor M) a) b) :
    regionData.Represents forgetArrow (Outward.relabelIncoming hermitianData (Groupoid.inv
      (show A ⟶ (Boundary.empty Component).sum A from Boundary.unitL A)) x) a b := by
  apply h.relabelIncoming
  apply pull_injective componentFunctor (Boundary.unitL A)
  rw [← pull_comp, Groupoid.comp_inv, pull_id, pull_unitL]

theorem Represents.unit_out {x : BordismIsoClass boundaryFunctor hermitianData A ((Boundary.empty
    Component).sum B)}
    (h : regionData.Represents forgetArrow x a (join componentFunctor (nil componentFunctor M) b)) :
    regionData.Represents forgetArrow (Outward.relabelOutgoing hermitianData (Groupoid.inv
      (show B ⟶ (Boundary.empty Component).sum B from Boundary.unitL B)) x) a b := by
  apply h.relabelOutgoing
  apply pull_injective componentFunctor (Boundary.unitL B)
  rw [← pull_comp, Groupoid.comp_inv, pull_id, pull_unitL]

end Realization

end Wormholes.Spatial.Germ.Outward
