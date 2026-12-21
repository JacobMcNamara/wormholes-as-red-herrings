module

public import Wormholes.GermCylinderGluingPushout
public import Wormholes.GermGluingComparison

/-!
# The semigroup law for cylinders (3.22)

Suppose the cylinders with the indicated boundary identifications are
among the allowed bordisms and gluing is defined. Assume also that a
map out of the common germ is determined by its restrictions to the
components of the spatial manifold. The pushout then computes the
composite, including both boundary identifications.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.TranslationInvariantStructure

open Filter
open scoped Topology

open CategoryTheory Set Cylinder SectionGerm
open scoped Manifold ContDiff

universe v u w b
variable {D : Type v} {Y : D → Type u} [∀ i, TopologicalSpace (Y i)]
  {admissibility : Rule Y} {sheaves : StructureSheaves.{v,u,w} Y} {pullbacks : Pullbacks admissibility sheaves}
    {i : D}
  {B : Type b} [TopologicalSpace B]
  {C : TimeCoordinates admissibility i B}
  (T : TranslationInvariantStructure pullbacks C) [CompactSpace B]
  {s t : ℝ}

open Outward Outward.ComponentMaps
universe j
variable {L M : Type*} [Groupoid L] [Groupoid M]
  {U : M ⥤ Boundary.{j} L} {Φ : L ⥤ StructuredRegion pullbacks.action} {hermitianData : Boundary.HermitianData L}
  {regionData : Realization U Φ} {forgetArrow : ForgetArrowOfTime hermitianData Φ} {A : Boundary.{j} L}
  {a : ComponentMaps Φ A T.zeroSlice}


theorem isComposite [T2Space (Y i)] (ha : ∀ {Z : StructuredRegion pullbacks.action} {m n : T.zeroSlice ⟶ Z},
    post Φ a m = post Φ a n → m = n) (hs : 0 < s) (ht : 0 < t)
    {f g z : BordismIsoClass U hermitianData A A}
    (hf : regionData.Represents forgetArrow f (post Φ a (T.start hs)) (post Φ a (T.finish hs)))
    (hg : regionData.Represents forgetArrow g (post Φ a (T.start ht)) (post Φ a (T.finish ht)))
    (hz : regionData.Represents forgetArrow z (post Φ a (T.start (add_pos hs ht)))
      (post Φ a (T.finish (add_pos hs ht)))) : regionData.IsComposite forgetArrow g f z := by
  apply Realization.isComposite_of_pushout (T.pushout hs ht) a ha hf hg
  rw [← post_comp, ← post_comp, T.start_left, T.finish_right]
  exact hz

/-- For each t > 0, [0,t] × B with the prescribed incoming and outgoing
boundary identifications represents a bordism from A to A. -/
def HasCylinders (regionData : Realization U Φ) (forgetArrow : ForgetArrowOfTime hermitianData Φ)
    (a : ComponentMaps Φ A T.zeroSlice) : Prop :=
  ∀ t : ℝ, ∀ ht : 0 < t, ∃ f : BordismIsoClass U hermitianData A A,
    regionData.Represents forgetArrow f (post Φ a (T.start ht)) (post Φ a (T.finish ht))

namespace HasCylinders
variable {T} (d : T.HasCylinders regionData forgetArrow a)

def cylinder (t : ℝ) (ht : 0 < t) : BordismIsoClass U hermitianData A A := (d t ht).choose

theorem represents_cylinder (t : ℝ) (ht : 0 < t) :
    regionData.Represents forgetArrow (d.cylinder t ht) (post Φ a (T.start ht)) (post Φ a (T.finish ht)) :=
  (d t ht).choose_spec

theorem unique (ht : 0 < t) {f : BordismIsoClass U hermitianData A A}
    (h : regionData.Represents forgetArrow f (post Φ a (T.start ht)) (post Φ a (T.finish ht))) :
    f = d.cylinder t ht :=
  h.eq (d.represents_cylinder t ht)

theorem append [T2Space (Y i)] (h : regionData.ClosedUnderGluing forgetArrow)
    (ha : ∀ {Z : StructuredRegion pullbacks.action} {m n : T.zeroSlice ⟶ Z}, post Φ a m = post Φ a n → m = n)
    (hs : 0 < s) (ht : 0 < t) :
    d.cylinder (s+t) (add_pos hs ht) = h.compose (d.cylinder s hs) (d.cylinder t ht) := by
  simpa only [add_comm t s] using (h.compose_eq_iff.mpr (T.isComposite ha ht hs (d.represents_cylinder t ht)
    (d.represents_cylinder s hs)
    (d.represents_cylinder (t+s) (add_pos ht hs)))).symm

end HasCylinders

end Wormholes.Spatial.Germ.TranslationInvariantStructure
