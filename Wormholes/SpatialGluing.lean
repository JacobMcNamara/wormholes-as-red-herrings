module

public import Wormholes.SpatialBordismIsoClasses
public import Wormholes.SpatialGluingIso

/-!
# Composition of bordisms by gluing along B

For f : A ⟶ B and g : B ⟶ X, glue representatives by a pushout
along the two copies of B. Changing the representatives induces
an isomorphism of the pushouts relative to A and X. Under
`ClosedUnderGluing` this defines g ∘ f on bordisms.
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

/-- One pair of representatives and their pushout suffice to check gluing. -/
def IsComposite (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (f : BordismIsoClass boundaryFunctor hermitianData A B) (z : BordismIsoClass boundaryFunctor hermitianData
    A X) : Prop :=
  ∃ (M N : E) (a : ComponentMaps componentFunctor A M) (b : ComponentMaps componentFunctor B M)
    (c : ComponentMaps componentFunctor B N)
    (d : ComponentMaps componentFunctor X N) (p : BoundaryPushout b c),
    regionData.Represents forgetArrow f a b ∧ regionData.Represents forgetArrow g c d ∧
      regionData.Represents forgetArrow z (post componentFunctor a p.leftMap)
      (post componentFunctor d p.rightMap)

/-- For every f : A ⟶ B and g : B ⟶ X, gluing representatives
along B by a pushout gives a bordism A ⟶ X. -/
def ClosedUnderGluing : Prop :=
  ∀ {A B X : Boundary.{w} Component} (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (f : BordismIsoClass boundaryFunctor hermitianData A B), ∃ z, regionData.IsComposite forgetArrow g f z

variable {regionData forgetArrow} {g : BordismIsoClass boundaryFunctor hermitianData B X}
  {f : BordismIsoClass boundaryFunctor hermitianData A B} {z z' : BordismIsoClass boundaryFunctor hermitianData
  A X}
  {a : ComponentMaps componentFunctor A M} {b : ComponentMaps componentFunctor B M}
    {c : ComponentMaps componentFunctor B N} {d : ComponentMaps componentFunctor X N}

theorem IsComposite.on_boundaryMaps (h : regionData.IsComposite forgetArrow g f z)
    (hf : regionData.Represents forgetArrow f a b) (hg : regionData.Represents forgetArrow g c d) :
    ∃ p : BoundaryPushout b c, regionData.Represents forgetArrow z (post componentFunctor a p.leftMap)
      (post componentFunctor d p.rightMap) := by
  obtain ⟨M',N',a',b',c',d',p,hf',hg',hz⟩ := h
  obtain ⟨i,rfl,rfl⟩ := hf'.compare hf
  obtain ⟨j,rfl,rfl⟩ := hg'.compare hg
  refine ⟨p.rebase i j, ?_⟩
  change regionData.Represents forgetArrow z (post componentFunctor (post componentFunctor a' i.hom)
    (i.inv ≫ p.leftMap))
    (post componentFunctor (post componentFunctor d' j.hom) (j.inv ≫ p.rightMap))
  rw [← post_comp, ← post_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  exact hz

theorem IsComposite.on_cone (h : regionData.IsComposite forgetArrow g f z)
    (hf : regionData.Represents forgetArrow f a b) (hg : regionData.Represents forgetArrow g c d)
    (p : BoundaryPushout b c) : regionData.Represents forgetArrow z (post componentFunctor a p.leftMap)
      (post componentFunctor d p.rightMap) := by
  obtain ⟨q,hq⟩ := h.on_boundaryMaps hf hg
  obtain ⟨u,⟨ul,ur⟩,_⟩ := q.universal p.leftMap p.rightMap p.match_ends
  obtain ⟨v,⟨vl,vr⟩,_⟩ := p.universal q.leftMap q.rightMap q.match_ends
  let e : q.apex ≅ p.apex := ⟨u,v,by
    apply q.ext <;> simp only [← Category.assoc, ul, ur, vl, vr, Category.comp_id],by
    apply p.ext <;> simp only [← Category.assoc, vl, vr, ul, ur, Category.comp_id]⟩
  have hx := hq.transport e
  change regionData.Represents forgetArrow z (post componentFunctor (post componentFunctor a q.leftMap) u)
    (post componentFunctor (post componentFunctor d q.rightMap) u) at hx
  rwa [← post_comp, ← post_comp, ul, ur] at hx

theorem IsComposite.unique (h : regionData.IsComposite forgetArrow g f z)
    (k : regionData.IsComposite forgetArrow g f z') : z = z' := by
  obtain ⟨_,_,_,_,_,_,p,hf,hg,hz⟩ := h
  exact hz.eq (k.on_cone hf hg p)

namespace ClosedUnderGluing

variable (h : regionData.ClosedUnderGluing forgetArrow)

def compose (g : BordismIsoClass boundaryFunctor hermitianData B X) (f : BordismIsoClass boundaryFunctor
    hermitianData A B) : BordismIsoClass boundaryFunctor hermitianData A X :=
  Classical.choose (h g f)

theorem isComposite (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (f : BordismIsoClass boundaryFunctor hermitianData A B) : regionData.IsComposite forgetArrow g f
    (h.compose g f) :=
  Classical.choose_spec (h g f)

theorem compose_eq_iff : h.compose g f = z ↔ regionData.IsComposite forgetArrow g f z :=
  ⟨fun hz => hz ▸ h.isComposite g f, (h.isComposite g f).unique⟩

end ClosedUnderGluing

end Realization

end Wormholes.Spatial.Germ.Outward
