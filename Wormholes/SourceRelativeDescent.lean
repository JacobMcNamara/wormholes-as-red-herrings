module

public import Wormholes.SourcePathSquare
import all TauCeti.Topology.Homotopy.HomotopyPullback.Basic

/-!
# Identifications on an overlap and the components of a homotopy pullback

For the sheaf 𝓧 in §3.1 a point of the homotopy pullback specifies
two local 𝓧-structures and a path identifying their restrictions.
For π₀ we keep the class of the path relative to its endpoints.
`GluingDatum.path_iff` proves the criterion for two such choices to
give the same component, with prescribed identifications on both
pieces. This is the form of descent used for 𝓧-isomorphism classes.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.PathDescent

open CategoryTheory TauCeti TauCeti.HomotopyPullback
open scoped unitInterval

universe u v w z
variable {A : Type u} {B : Type v} {C : Type w} {X : Type z}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace X]

local notation "Π₁" => FundamentalGroupoid.map
local notation "at₀" => FundamentalGroupoid.mk


variable (f : C(A,B)) (g : C(C,B))

/-- A pair of points and an identification of their images in the
fundamental groupoid of the overlap. -/
structure GluingDatum where
  left : A
  right : C
  identification : at₀ (f left) ⟶ at₀ (g right)

variable {f g}

namespace GluingDatum

def restrict (x : HomotopyPullback f g) : GluingDatum f g :=
  ⟨fst f g x,snd f g x,arrow (path x)⟩

theorem onto : Function.Surjective (restrict (f := f) (g := g)) := by
  rintro ⟨a,c,p⟩
  obtain ⟨r,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  exact ⟨mk' a c r,rfl⟩

/-- Compare with arbitrary specified identifications on both sides. -/
def Compatible (x y : GluingDatum f g) (u : at₀ x.left ⟶ at₀ y.left)
    (v : at₀ x.right ⟶ at₀ y.right) : Prop :=
  (Π₁ f).map u ≫ y.identification = x.identification ≫ (Π₁ g).map v

def Related (x y : GluingDatum f g) : Prop :=
  ∃ u v, x.Compatible y u v

theorem path_iff (x y : HomotopyPullback f g)
    (u : at₀ (fst f g x) ⟶ at₀ (fst f g y))
    (v : at₀ (snd f g x) ⟶ at₀ (snd f g y)) :
    (restrict x).Compatible (restrict y) u v ↔
      ∃ r : Path x y, (Π₁ (fst f g)).map (arrow r) = u ∧
        (Π₁ (snd f g)).map (arrow r) = v := by
  constructor
  · intro h
    have e : lift (fst f g) (snd f g) (homotopy f g) = .id _ := by
      ext x : 1
      exact HomotopyPullback.ext rfl rfl fun _ => rfl
    have k : (lift (fst f g) (snd f g) (homotopy f g)).IsWeakHomotopyEquivalence := by
      rw [e]
      exact ContinuousMap.IsWeakHomotopyEquivalence.id
    obtain ⟨p,hp⟩ := fill_cone (homotopy f g) k (at₀ x) (at₀ y) u v h
    obtain ⟨r,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    exact ⟨r,hp⟩
  · rintro ⟨r,rfl,rfl⟩
    unfold Compatible restrict
    erw [map_map,map_map]
    exact (FundamentalGroupoidFunctor.homotopicMapsNatIso (homotopy f g)).naturality (arrow r)

theorem related_iff (x y : HomotopyPullback f g) :
    (restrict x).Related (restrict y) ↔ Joined x y := by
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨r,-⟩ := (path_iff x y u v).mp h
    exact ⟨r⟩
  · rintro ⟨r⟩
    exact ⟨_,_,(path_iff x y _ _).mpr ⟨r,rfl,rfl⟩⟩

def relation (f : C(A,B)) (g : C(C,B)) : Setoid (GluingDatum f g) where
  r := Related
  iseqv := by
    constructor
    · intro x
      obtain ⟨x,rfl⟩ := onto x
      exact (related_iff x x).mpr (Joined.refl x)
    · intro x y
      obtain ⟨x,rfl⟩ := onto x
      obtain ⟨y,rfl⟩ := onto y
      rw [related_iff,related_iff]
      exact Joined.symm
    · intro x y z
      obtain ⟨x,rfl⟩ := onto x
      obtain ⟨y,rfl⟩ := onto y
      obtain ⟨z,rfl⟩ := onto z
      rw [related_iff,related_iff,related_iff]
      exact Joined.trans

/-- Taking the quotient by compatible identifications computes π₀ of
the homotopy pullback. -/
def components (f : C(A,B)) (g : C(C,B)) :
    ZerothHomotopy (HomotopyPullback f g) ≃ Quotient (relation f g) :=
  Equiv.ofBijective
    (ZerothHomotopy.lift (fun x => Quotient.mk (relation f g) (restrict x))
      (fun {x y} p => Quotient.sound ((related_iff x y).mpr ⟨p⟩))) (by
    constructor
    · intro x y
      obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective x
      obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective y
      exact fun e => Quotient.sound ((related_iff x y).mp (Quotient.exact e))
    · rintro ⟨z⟩
      obtain ⟨x,rfl⟩ := onto z
      exact ⟨ZerothHomotopy.mk x,rfl⟩)

theorem components_mk (x : HomotopyPullback f g) :
    components f g (ZerothHomotopy.mk x) = Quotient.mk (relation f g) (restrict x) := rfl

end GluingDatum

/-- A weak equivalence identifies components. -/
def componentEquiv {i : C(X,A)} (h : i.IsWeakHomotopyEquivalence) :
    ZerothHomotopy X ≃ ZerothHomotopy A :=
  Equiv.ofBijective
    (ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (i x))
      (fun {_ _} p => ZerothHomotopy.sound (p.map i.continuous))) (by
    constructor
    · intro x y
      obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective x
      obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective y
      exact fun e => Quotient.sound (h.joined_iff.mp (Quotient.exact e))
    · intro a
      obtain ⟨a,rfl⟩ := ZerothHomotopy.mk_surjective a
      obtain ⟨x,hx⟩ := h.exists_joined a
      exact ⟨ZerothHomotopy.mk x,Quotient.sound hx⟩)

variable {i : C(X,A)} {j : C(X,C)} (H : (f.comp i).Homotopy (g.comp j))

/-- Glue the entire coherent diagram first, then take components.
The comparison is bijective for the actual transition, including
the composition homotopy of the presheaf. -/
def gluedClasses (h : (lift i j H).IsWeakHomotopyEquivalence) :
    ZerothHomotopy X ≃ Quotient (GluingDatum.relation f g) :=
  (componentEquiv h).trans (GluingDatum.components f g)

theorem gluedClasses_mk (h : (lift i j H).IsWeakHomotopyEquivalence) (x : X) :
    gluedClasses H h (ZerothHomotopy.mk x) =
      Quotient.mk (GluingDatum.relation f g) ⟨i x,j x,arrow (H.evalAt x)⟩ := by
  exact Quotient.sound ((GluingDatum.relation f g).refl (GluingDatum.restrict (lift i j H x)))

/-- Fix b : B. Two points (a, γ) and (a′, γ′) of the homotopy fiber of f at b
lie in the same component precisely when a path class u : a ⟶ a′ satisfies
[f(u)] ≫ [γ′] = [γ]. The endpoint b stays fixed throughout. -/
theorem fixed_side_iff (b : B)
    (x y : HomotopyPullback f (ContinuousMap.const Unit b)) :
    Joined x y ↔ ∃ u : at₀ (fst _ _ x) ⟶ at₀ (fst _ _ y),
      (Π₁ f).map u ≫ arrow (path y) = arrow (path x) := by
  rw [← GluingDatum.related_iff]
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
    change (Π₁ f).map u ≫ arrow (path y) = arrow (path x) ≫ 𝟙 (at₀ b) at h
    exact ⟨u,h.trans (Category.comp_id _)⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,𝟙 (at₀ ()),hu.trans (Category.comp_id _).symm⟩

end Wormholes.Source.PathDescent
