module

public import Wormholes.GermBundleGermRepresentatives

/-!
# Recovering bundle morphisms as ambient germs

Both the representative of the base map and the fiber coordinate
must agree near the support. With fixed ambient frames this is
exactly equality of arrows in the category used for gluing.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Filter
open scoped Topology

open Set CategoryTheory
universe u v w t
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
  {G : Type t} [Group G]
variable {A B C D : RegionWithBundle action G}
open FrameGerm

variable {U : Frames A} {V : Frames B} {W : Frames C}

structure Rep (U : Frames A) (V : Frames B) where
  down : Region.Rep A.base.region B.base.region
  xStructure : action.pull (Region.mk down) B.base.xStructure = A.base.xStructure
  gauge : A.Points → G
  valid : U.Lift V down gauge

namespace Rep

def toHom (p : Rep U V) : A ⟶ B where
  down := ⟨Region.mk p.down,p.xStructure⟩
  gauge x := p.gauge x.val
  valid := U.support_map V p.down p.gauge p.valid

def Agree (p q : Rep U V) : Prop :=
  p.down.Agree q.down ∧ p.gauge =ᶠ[𝓝ˢ A.support] q.gauge

theorem toHom_eq_iff (p q : Rep U V) : p.toHom = q.toHom ↔ p.Agree q := by
  constructor
  · intro h
    have e : p.down.Agree q.down :=
      Region.mk_eq.mp (congrArg (fun f : A ⟶ B => f.down.val) h)
    refine ⟨e,eventually_nhdsSet_iff_forall.mpr ?_⟩
    intro x hx
    have eq : p.gauge x = q.gauge x := congrArg (fun f : A ⟶ B => f.gauge ⟨x,hx⟩) h
    have k : Matches U.chart (V.along p.down) q.gauge x := by
      filter_upwards [e x hx,q.valid x hx] with y hy ky
      unfold Frames.along at ky ⊢
      rw [(e x hx).self_of_nhds,hy]
      exact ky
    exact (p.valid x hx).unique k eq
  · rintro ⟨h,e⟩
    exact hom_ext (StructuredRegion.hom_ext (Region.mk_eq.mpr h))
      (fun x => e.self_of_nhdsSet x.property)

variable (U V)

theorem onto [T2Space A.Points] [RegularSpace A.Points] :
    Function.Surjective (toHom : Rep U V → (A ⟶ B)) := by
  intro f
  obtain ⟨p,hp⟩ := Region.presentation f.down.val
  have h : A.bundle.Intertwines B.bundle (Region.point (Region.mk p)) f.gauge := by
    rw [hp]
    exact f.valid
  obtain ⟨b,e,k⟩ := U.extend V p h
  have m : action.pull (Region.mk p) B.base.xStructure = A.base.xStructure := by
    rw [hp]
    exact f.down.property
  exact ⟨⟨p,m,b,k⟩,hom_ext (StructuredRegion.hom_ext hp) e⟩

def setoid : Setoid (Rep U V) where
  r := Agree
  iseqv := ⟨fun _ => (toHom_eq_iff _ _).mp rfl,
    fun h => (toHom_eq_iff _ _).mp ((toHom_eq_iff _ _).mpr h).symm,
    fun h k => (toHom_eq_iff _ _).mp
      (((toHom_eq_iff _ _).mpr h).trans ((toHom_eq_iff _ _).mpr k))⟩

def equiv [T2Space A.Points] [RegularSpace A.Points] :
    Quotient (setoid U V) ≃ (A ⟶ B) := by
  let f : Quotient (setoid U V) → (A ⟶ B) := Quotient.lift toHom (fun p q => (toHom_eq_iff p q).mpr)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y
    induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
        exact fun h => Quotient.sound ((toHom_eq_iff x y).mp h)
  · intro g
    obtain ⟨p,rfl⟩ := onto U V g
    exact ⟨Quotient.mk _ p,rfl⟩

theorem equiv_mk [T2Space A.Points] [RegularSpace A.Points] (p : Rep U V) :
    equiv U V (Quotient.mk _ p) = p.toHom := rfl

end Rep

end Wormholes.Spatial.Germ.RegionWithBundle
