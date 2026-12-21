module

public import Wormholes.SpatialBoundaryIdentifications

/-!
# Equality of bordisms relative to the boundary

Two representatives give the same bordism A ⟶ B precisely when
an isomorphism of their regions commutes with both families of
boundary maps. The proof first treats the case where the entire
boundary is outgoing, then uses (3.10).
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

variable {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow :
  ForgetArrowOfTime hermitianData componentFunctor}

theorem RepresentsOutgoing.compare {x : OutgoingIsoClass boundaryFunctor A}
    {a : ComponentMaps componentFunctor A M} {a' : ComponentMaps componentFunctor A N}
    (h : regionData.RepresentsOutgoing x a) (k : regionData.RepresentsOutgoing x a') :
    ∃ f : M ≅ N, post componentFunctor a f.hom = a' := by
  obtain ⟨X,c,i,rfl,rfl⟩ := h
  obtain ⟨Y,d,j,he,rfl⟩ := k
  obtain ⟨f,hf⟩ := present_eq.mp he.symm
  refine ⟨i.symm ≪≫ regionData.region.mapIso (asIso f) ≪≫ j,?_⟩
  change post componentFunctor _ (i.inv ≫ regionData.region.map f ≫ j.hom) = _
  rw [← post_comp, Iso.hom_inv_id_assoc, post_comp, post_pull componentFunctor c, regionData.natural,
    ← pull_comp, hf]

theorem Represents.compare {x : BordismIsoClass boundaryFunctor hermitianData A B}
    {a : ComponentMaps componentFunctor A M} {b : ComponentMaps componentFunctor B M}
    {a' : ComponentMaps componentFunctor A N} {b' : ComponentMaps componentFunctor B N}
      (h : regionData.Represents forgetArrow x a b) (k : regionData.Represents forgetArrow x a' b') :
    ∃ f : M ≅ N, post componentFunctor a f.hom = a' ∧ post componentFunctor b f.hom = b' := by
  obtain ⟨f,hf⟩ := RepresentsOutgoing.compare h k
  rw [post_join, forgetArrow.post_incoming, join_eq] at hf
  exact ⟨f, forgetArrow.incoming_inj hf.2, hf.1⟩

theorem Represents.eq_iff {x y : BordismIsoClass boundaryFunctor hermitianData A B}
    {a : ComponentMaps componentFunctor A M} {b : ComponentMaps componentFunctor B M}
    {a' : ComponentMaps componentFunctor A N} {b' : ComponentMaps componentFunctor B N}
      (h : regionData.Represents forgetArrow x a b) (k : regionData.Represents forgetArrow y a' b') :
    x = y ↔ ∃ f : M ≅ N, post componentFunctor a f.hom = a' ∧ post componentFunctor b f.hom = b' := by
  constructor
  · rintro rfl
    exact h.compare k
  · rintro ⟨f,hi,ho⟩
    exact h.iso k f hi ho

end Realization

end Wormholes.Spatial.Germ.Outward
