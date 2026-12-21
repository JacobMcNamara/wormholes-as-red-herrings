module

public import Wormholes.SpatialBordismUnion
public import Wormholes.SpatialOutwardAssociator

/-!
# Associativity of disjoint union on bordisms

The two coproducts of three regions are canonically isomorphic.
Comparison on the three inclusions gives the associator on the
boundary, hence the same bordism after this identification.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps

universe w u v e h i j

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {componentFunctor : Component ⥤ E} {regionData : Realization boundaryFunctor componentFunctor}
    {unionData : Union boundaryFunctor}

private theorem union_assoc_iso {M N S : E} (p : UnionCone M N) (q : UnionCone N S)
    (r : UnionCone p.apex S) (s : UnionCone M q.apex) :
    ∃ u : r.apex ≅ s.apex, p.leftMap ≫ r.leftMap ≫ u.hom = s.leftMap ∧
      p.rightMap ≫ r.leftMap ≫ u.hom = q.leftMap ≫ s.rightMap ∧ r.rightMap ≫ u.hom = q.rightMap ≫
        s.rightMap := by
  obtain ⟨a,⟨al,ar⟩,_⟩ := p.universal s.leftMap (q.leftMap ≫ s.rightMap)
  obtain ⟨b,⟨bl,br⟩,_⟩ := q.universal (p.rightMap ≫ r.leftMap) r.rightMap
  obtain ⟨u,⟨ul,ur⟩,_⟩ := r.universal a (q.rightMap ≫ s.rightMap)
  obtain ⟨v,⟨vl,vr⟩,_⟩ := s.universal (p.leftMap ≫ r.leftMap) b
  have huv : u ≫ v = 𝟙 _ := by
    apply r.ext
    · rw [← Category.assoc,ul,Category.comp_id]
      apply p.ext
      · rw [← Category.assoc,al,vl]
      · rw [← Category.assoc,ar,Category.assoc,vr,bl]
    · rw [← Category.assoc,ur,Category.assoc,vr,br,Category.comp_id]
  have hvu : v ≫ u = 𝟙 _ := by
    apply s.ext
    · rw [← Category.assoc,vl,Category.assoc,ul,al,Category.comp_id]
    · rw [← Category.assoc,vr,Category.comp_id]
      apply q.ext
      · rw [← Category.assoc,bl,Category.assoc,ul,ar]
      · rw [← Category.assoc,br,ur]
  refine ⟨⟨u,v,huv,hvu⟩,?_,?_,ur⟩
  · exact (congrArg (p.leftMap ≫ ·) ul).trans al
  · exact (congrArg (p.rightMap ≫ ·) ul).trans ar

private theorem pull_reassoc {A B X : Boundary.{w} Component} {T : E}
    (a : ComponentMaps componentFunctor A T) (b : ComponentMaps componentFunctor B T)
      (c : ComponentMaps componentFunctor X T) :
    pull componentFunctor (Boundary.assoc A B X) (join componentFunctor a (join componentFunctor b c)) =
      join componentFunctor (join componentFunctor a b) c := by
  have hid {P : Component} (f : componentFunctor.obj P ⟶ T) : componentFunctor.map (𝟙 P) ≫ f = f := by
    rw [componentFunctor.map_id, Category.id_comp]
  funext i
  rcases i with ((i | i) | i)
  · exact hid (a i)
  · exact hid (b i)
  · exact hid (c i)

namespace Realization

theorem Unions.pair_assoc (hu : regionData.Unions unionData) {A B X : Boundary.{w} Component}
    (x : OutgoingIsoClass boundaryFunctor A) (y : OutgoingIsoClass boundaryFunctor B)
      (z : OutgoingIsoClass boundaryFunctor X) :
    relabelBoundary (Boundary.assoc A B X) (unionData.pair (unionData.pair x y) z) = unionData.pair x
      (unionData.pair y z) := by
  obtain ⟨M,a,ha⟩ := regionData.exists_outgoingRepresentative x
  obtain ⟨N,b,hb⟩ := regionData.exists_outgoingRepresentative y
  obtain ⟨S,c,hc⟩ := regionData.exists_outgoingRepresentative z
  obtain ⟨p,hp⟩ := hu.pair ha hb
  obtain ⟨q,hq⟩ := hu.pair hb hc
  obtain ⟨r,hr⟩ := hu.pair hp hc
  obtain ⟨s,hs⟩ := hu.pair ha hq
  obtain ⟨u,hl,hm,hu'⟩ := union_assoc_iso p q r s
  refine RepresentsOutgoing.eq ((hr.transport u).relabelBoundary (Boundary.assoc A B X) _ ?_) hs
  simp only [post_join, pull_reassoc, ← post_comp, Category.assoc, hl, hm, hu']

theorem Unions.associative (hu : regionData.Unions unionData) : unionData.Associative := by
  intro P Q S
  have h := hu.pair_assoc (present P (𝟙 (boundaryFunctor.obj P))) (present Q (𝟙 (boundaryFunctor.obj Q)))
    (present S (𝟙 (boundaryFunctor.obj S)))
  simp only [Union.pair_present,Boundary.paired,Boundary.pair_id,Category.id_comp,
    relabelBoundary_present,present_eq] at h
  obtain ⟨f,hf⟩ := h
  refine ⟨f,?_⟩
  have he := congrArg (fun g => (Boundary.assoc (boundaryFunctor.obj P) (boundaryFunctor.obj Q)
    (boundaryFunctor.obj S) : _ ⟶ _) ≫ g) hf
  simpa only [Category.assoc,IsIso.hom_inv_id_assoc] using he

end Realization

end Wormholes.Spatial.Germ.Outward
