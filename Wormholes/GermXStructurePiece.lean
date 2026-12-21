module

public import Wormholes.GermXStructure
public import Wormholes.GermRegionPushout
public import Wormholes.GermSectionGlue

/-!
# The union of two regions with matching 𝓧-structures

A map from the union preserves its prescribed 𝓧-structure if this holds on
both pieces. This lifts the pushout of regions to one in which every
arrow is required to preserve the germ of the 𝓧-structure.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.StructuredRegion

open Filter
open scoped Topology

open CategoryTheory CategoryTheory.Limits Set
universe v u w

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
  {A B C D : StructuredRegion action}
  {i : I} {s t u v : Set (X i)} {hs : IsCompact s} {ht : IsCompact t}
  {hu : IsCompact u} {hv : IsCompact v}
  {x : SectionGerm (sheaves i) s} {y : SectionGerm (sheaves i) t}
  {z : SectionGerm (sheaves i) u} {d : SectionGerm (sheaves i) v}

theorem lift_pushout {a : D ⟶ A} {b : D ⟶ B} {l : A ⟶ C} {r : B ⟶ C}
    (p : IsPushout a.val b.val l.val r.val)
    (det : ∀ t : sheaves.At C.region,
      action.pull l.val t = A.xStructure → action.pull r.val t = B.xStructure → t = C.xStructure) :
    IsPushout a b l r := by
  apply Region.pushout_of_unique (hom_ext p.w)
  intro T f g he
  have hh : a.val ≫ f.val = b.val ≫ g.val := congrArg Subtype.val he
  let k := p.desc f.val g.val hh
  have kl : l.val ≫ k = f.val := p.inl_desc _ _ _
  have kr : r.val ≫ k = g.val := p.inr_desc _ _ _
  have hk : action.pull k T.xStructure = C.xStructure := by
    apply det
    · rw [← action.comp, kl]
      exact f.property
    · rw [← action.comp, kr]
      exact g.property
  refine ⟨⟨k,hk⟩,⟨hom_ext kl,hom_ext kr⟩,?_⟩
  rintro w ⟨hl,hr⟩
  exact hom_ext (p.hom_ext ((congrArg Subtype.val hl).trans kl.symm)
    ((congrArg Subtype.val hr).trans kr.symm))

def piece (action : Action admissibility sheaves) (hs : IsCompact s) (x : SectionGerm (sheaves i) s) :
    StructuredRegion action :=
  ⟨Region.piece admissibility s hs,x⟩

def incl (h : s ⊆ t) (he : y.restrict h = x) :
    piece action hs x ⟶ piece action ht y :=
  ⟨Region.incl h,(action.restrict (hs := hs) (ht := ht) h y).trans he⟩

theorem incl_comp (h : s ⊆ t) (k : t ⊆ u)
    (he : y.restrict h = x) (hk : z.restrict k = y) :
    incl (action := action) (hs := hs) (ht := ht) h he ≫ incl (ht := hu) k hk =
      incl (h.trans k) (by rw [← SectionGerm.restrict_restrict z k h, hk, he]) :=
  hom_ext (Region.incl_comp h k)

theorem ext_xStructure (l : s ⊆ u) (r : t ⊆ u) (e : s ∪ t = u)
    {p q : SectionGerm (sheaves i) u}
    (hl : p.restrict l = q.restrict l) (hr : p.restrict r = q.restrict r) : p = q := by
  subst u
  exact SectionGerm.ext_union hl hr

theorem pushout [T2Space (X i)] (l : s ⊆ u) (r : t ⊆ u) (e : s ∪ t = u)
    (a : v ⊆ s) (b : v ⊆ t) (h : s ∩ t = v)
    (hl : z.restrict l = x) (hr : z.restrict r = y)
    (ha : x.restrict a = d) (hb : y.restrict b = d) :
    IsPushout (incl (action := action) (hs := hv) (ht := hs) a ha) (incl (ht := ht) b hb)
      (incl (ht := hu) l hl) (incl r hr) := by
  apply lift_pushout (Region.pushout l r e a b h)
  intro t₀ h₁ h₂
  change (t₀ : SectionGerm (sheaves i) u) = z
  exact ext_xStructure l r e
    (((action.restrict (hs := hs) (ht := hu) l t₀).symm.trans h₁).trans hl.symm)
    (((action.restrict (hs := ht) (ht := hu) r t₀).symm.trans h₂).trans hr.symm)

end Wormholes.Spatial.Germ.StructuredRegion
