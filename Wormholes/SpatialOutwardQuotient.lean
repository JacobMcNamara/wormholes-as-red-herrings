module

public import Wormholes.SpatialOutwardSplit
public import Wormholes.SpatialKetBordism

/-!
# One boundary identification or two

A bordism A ⟶ B can be specified by identifying its boundary
with B ⊔ A^∨, or by giving separate identifications on the two
parts. The incoming part has the opposite arrow of time. These
constructions are inverse on 𝓧-isomorphism classes.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_trans pair_id pair_comp swap_trans swap_square
  appendEmpty appendEmpty_natural map_empty map_sum map_involutive_obj)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B U V X Y : Boundary.{w} Component}

def outgoingBoundaryIso (p : BordismRep (Split.incoming boundaryFunctor hermitianData)
    (Split.outgoing boundaryFunctor hermitianData) A B) :
    B.sum (hermitianData.dual A) ⟶ boundaryFunctor.obj p.representative.region :=
  paired p.outgoingIso (hermitianData.inverseDualIso p.incomingIso) ≫ p.representative.boundaryIso

def outgoingRepresentative (p : BordismRep (Split.incoming boundaryFunctor hermitianData)
    (Split.outgoing boundaryFunctor hermitianData) A B) : BordismIsoClass boundaryFunctor hermitianData A B :=
  present p.representative.region (outgoingBoundaryIso p)

def splitRepresentative (hermitianData : Boundary.HermitianData Component) (A B : Boundary.{w} Component)
    (P : RegionIndex) (c : B.sum (hermitianData.dual A) ⟶ boundaryFunctor.obj P) :
      BordismRep (Split.incoming boundaryFunctor hermitianData) (Split.outgoing boundaryFunctor hermitianData)
      A B :=
  ⟨⟨P,A,B,c⟩, 𝟙 A, 𝟙 B⟩

theorem collect_split (hermitianData : Boundary.HermitianData Component) (A B : Boundary.{w} Component)
    (P : RegionIndex) (c : B.sum (hermitianData.dual A) ⟶ boundaryFunctor.obj P) :
    outgoingRepresentative (splitRepresentative hermitianData A B P c) = present (R := boundaryFunctor) P c := by
  change present P (paired (𝟙 B) (hermitianData.inverseDualIso (𝟙 A)) ≫ c) = _
  rw [dual_id, paired, pair_id, Category.id_comp]

theorem split_collect (p : BordismRep (Split.incoming boundaryFunctor hermitianData)
    (Split.outgoing boundaryFunctor hermitianData) A B) :
    (splitRepresentative hermitianData A B p.representative.region (outgoingBoundaryIso p)).Matches p := by
  refine ⟨(show Split.Change _ _ from ⟨𝟙 _,p.incomingIso,p.outgoingIso,?_⟩), Category.id_comp _,
    Category.id_comp _⟩
  change outgoingBoundaryIso p ≫ boundaryFunctor.map (𝟙 p.representative.region) = outgoingBoundaryIso p
  rw [boundaryFunctor.map_id, Category.comp_id]

theorem collect_matches {p q : BordismRep (Split.incoming boundaryFunctor hermitianData)
    (Split.outgoing boundaryFunctor hermitianData) A B} (h : p.Matches q) :
    outgoingRepresentative p = outgoingRepresentative q := by
  obtain ⟨f,hi,ho⟩ := h
  change p.incomingIso ≫ f.input = q.incomingIso at hi
  change p.outgoingIso ≫ f.output = q.outgoingIso at ho
  refine present_eq.mpr ⟨f.region,?_⟩
  erw [outgoingBoundaryIso, outgoingBoundaryIso, Category.assoc, f.comm, ← Category.assoc, pair_comp,
    ← dual_comp, hi, ho]
  rfl

theorem split_matches {P Q : RegionIndex} {c : B.sum (hermitianData.dual A) ⟶ boundaryFunctor.obj P}
    {d : B.sum (hermitianData.dual A) ⟶ boundaryFunctor.obj Q} (f : P ⟶ Q) (h : c ≫ boundaryFunctor.map f = d) :
    (splitRepresentative hermitianData A B P c).Matches (splitRepresentative hermitianData A B Q d) := by
  refine ⟨(show Split.Change _ _ from ⟨f,𝟙 A,𝟙 B,?_⟩), Category.id_comp _, Category.id_comp _⟩
  change c ≫ boundaryFunctor.map f = paired (𝟙 B) (hermitianData.inverseDualIso (𝟙 A)) ≫ d
  rw [dual_id, paired, pair_id, Category.id_comp, h]

def twoEnds (boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component) (hermitianData :
    Boundary.HermitianData Component)
    (A B : Boundary.{w} Component) : BordismRep.Class (Split.incoming boundaryFunctor hermitianData)
      (Split.outgoing boundaryFunctor hermitianData) A B ≃ BordismIsoClass boundaryFunctor hermitianData A
      B where
  toFun := Quotient.lift outgoingRepresentative (fun _ _ => collect_matches)
  invFun := Quotient.lift (fun p : Representative boundaryFunctor (B.sum (hermitianData.dual A)) =>
    BordismRep.present (splitRepresentative hermitianData A B p.region p.boundaryIso)) (by
      rintro p q ⟨f,hf⟩
      exact BordismRep.present_eq.mpr (split_matches f hf))
  left_inv x := by
    obtain ⟨p,rfl⟩ := BordismRep.presentation x
    exact BordismRep.present_eq.mpr (split_collect p)
  right_inv x := by
    obtain ⟨P,c,rfl⟩ := presentation x
    exact collect_split hermitianData A B P c

theorem twoEnds_present (p : BordismRep (Split.incoming boundaryFunctor hermitianData)
    (Split.outgoing boundaryFunctor hermitianData) A B) :
    twoEnds boundaryFunctor hermitianData A B (BordismRep.present p) = outgoingRepresentative p := rfl

theorem twoEnds_change (u : A ⟶ U) (v : B ⟶ V) (x : BordismRep.Class (Split.incoming boundaryFunctor
    hermitianData) (Split.outgoing boundaryFunctor hermitianData) A B) :
    twoEnds boundaryFunctor hermitianData U V (BordismRep.relabelBoundaries (inv u) v x) =
      change hermitianData u v (twoEnds boundaryFunctor hermitianData A B x) := by
  obtain ⟨p,rfl⟩ := BordismRep.presentation x
  erw [BordismRep.relabelBoundaries_present, twoEnds_present, twoEnds_present, change,
    outgoingRepresentative, outgoingRepresentative, relabelBoundary_present, Boundary.pair_inv,
      outgoingBoundaryIso, outgoingBoundaryIso]
  change present p.representative.region (paired (inv v ≫ p.outgoingIso) (hermitianData.inverseDualIso (inv u ≫
    p.incomingIso)) ≫
    p.representative.boundaryIso) = _
  erw [dual_comp, ← Category.assoc, pair_comp]
  have hi : hermitianData.inverseDualIso (inv u) = inv (hermitianData.inverseDualIso u) :=
    (Boundary.map hermitianData.reverseArrowOfTime).map_inv u
  rw [hi]

theorem twoEnds_outgoing (v : B ⟶ V) (x : BordismRep.Class (Split.incoming boundaryFunctor hermitianData)
    (Split.outgoing boundaryFunctor hermitianData) A B) :
    twoEnds boundaryFunctor hermitianData A V (BordismRep.post v x) = relabelOutgoing hermitianData v
      (twoEnds boundaryFunctor hermitianData A B x) := by
  rw [outgoing_as_change, ← twoEnds_change]
  simp [BordismRep.post]

end Wormholes.Spatial.Germ.Outward
