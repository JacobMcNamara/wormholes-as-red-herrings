module

public import Wormholes.SpatialBoundaryCoequalizer
public import Wormholes.SpatialBordismIsoClasses

/-!
# The super-trace of a bordism (3.27)

Identify the two copies of B on N : B ⟶ B using the given boundary
identifications. `IsSupertrace` expresses this on representatives, and
`ClosedUnderSupertrace.supertrace` gives the class of the result.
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


/-- z is the result of gluing the incoming and outgoing copies of A
in x directly, as in (3.27). For the ordinary trace (3.28), first
change the outgoing boundary identification by θ_A. -/
def IsSupertrace (x : BordismIsoClass boundaryFunctor hermitianData A A)
    (z : BordismIsoClass boundaryFunctor hermitianData (Boundary.empty Component) (Boundary.empty Component)) :
    Prop :=
  ∃ (M : E) (a b : ComponentMaps componentFunctor A M) (p : BoundaryCoequalizer a b),
    regionData.Represents forgetArrow x a b ∧ regionData.Represents forgetArrow z (nil componentFunctor p.apex)
      (nil componentFunctor p.apex)

def ClosedUnderSupertrace : Prop :=
  ∀ {A : Boundary.{w} Component} (x : BordismIsoClass boundaryFunctor hermitianData A A), ∃ z,
    regionData.IsSupertrace forgetArrow x z

variable {regionData forgetArrow} {x : BordismIsoClass boundaryFunctor hermitianData A A}
  {z z' : BordismIsoClass boundaryFunctor hermitianData (Boundary.empty Component) (Boundary.empty Component)}
  {a b : ComponentMaps componentFunctor A M}

theorem IsSupertrace.on_boundaryMaps (h : regionData.IsSupertrace forgetArrow x z)
    (hx : regionData.Represents forgetArrow x a b) :
    ∃ p : BoundaryCoequalizer a b, regionData.Represents forgetArrow z (nil componentFunctor p.apex)
      (nil componentFunctor p.apex) := by
  obtain ⟨M',a',b',p,hx',hz⟩ := h
  obtain ⟨i,rfl,rfl⟩ := hx'.compare hx
  exact ⟨p.rebase i,hz⟩

theorem IsSupertrace.on_cone (h : regionData.IsSupertrace forgetArrow x z)
    (hx : regionData.Represents forgetArrow x a b)
    (p : BoundaryCoequalizer a b) : regionData.Represents forgetArrow z (nil componentFunctor p.apex)
      (nil componentFunctor p.apex) := by
  obtain ⟨q,hq⟩ := h.on_boundaryMaps hx
  obtain ⟨f,_⟩ := q.comparison p
  have hh := hq.transport f
  rwa [post_nil] at hh

theorem IsSupertrace.unique (h : regionData.IsSupertrace forgetArrow x z)
    (k : regionData.IsSupertrace forgetArrow x z') : z = z' := by
  obtain ⟨_,_,_,p,hx,hz⟩ := h
  exact hz.eq (k.on_cone hx p)

namespace ClosedUnderSupertrace

variable (h : regionData.ClosedUnderSupertrace forgetArrow)

def supertrace (x : BordismIsoClass boundaryFunctor hermitianData A A) : BordismIsoClass boundaryFunctor
    hermitianData (Boundary.empty Component) (Boundary.empty Component) :=
  Classical.choose (h x)

theorem isSupertrace (x : BordismIsoClass boundaryFunctor hermitianData A A) :
    regionData.IsSupertrace forgetArrow x (h.supertrace x) :=
  Classical.choose_spec (h x)

theorem supertrace_eq_iff : h.supertrace x = z ↔ regionData.IsSupertrace forgetArrow x z :=
  ⟨fun hz => hz ▸ h.isSupertrace x, (h.isSupertrace x).unique⟩

end ClosedUnderSupertrace

end Realization

end Wormholes.Spatial.Germ.Outward
