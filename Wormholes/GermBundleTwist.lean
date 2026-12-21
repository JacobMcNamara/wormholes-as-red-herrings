module

public import Wormholes.GermBundleRegion
public import Wormholes.GermLocalMap
public import Wormholes.SpatialOutgoingBoundaryIdentifications

/-!
# Central fiber automorphisms and extension of a boundary twist

Left multiplication by a central element commutes with chart changes
and all morphisms of regions with bundles. It extends the twist when
the boundary functor identifies the twist with that fiber action.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open CategoryTheory Filter Outward

universe u v w t z
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
    {G : Type t} [Group G]

variable (c : G) (hc : ∀ g : G, c * g = g * c)

def centralMap (A : RegionWithBundle action G) : A ⟶ A where
  down := 𝟙 A.base
  gauge _ := c
  valid := by
    intro x
    apply Eventually.of_forall
    intro y
    simp only [StructuredRegion.id_val,Region.point_id]
    exact (hc _).symm

@[simp] theorem centralMap_down (A : RegionWithBundle action G) :
    (centralMap c hc A).down = 𝟙 A.base := rfl

@[simp] theorem centralMap_gauge (A : RegionWithBundle action G) (x : A.support) :
    (centralMap c hc A).gauge x = c := rfl

theorem centralMap_total (A : RegionWithBundle action G) (p : A.bundle.Total) :
    A.bundle.mapTotal A.bundle (Region.point (centralMap c hc A).down.val)
      (centralMap c hc A).gauge p = ⟨p.base,c * p.coord⟩ := by
  simp only [LocalSystem.mapTotal,centralMap_down,centralMap_gauge,StructuredRegion.id_val,Region.point_id]

theorem centralMap_natural {A B : RegionWithBundle action G} (f : A ⟶ B) :
    f ≫ centralMap c hc B = centralMap c hc A ≫ f := by
  apply hom_ext
  · rw [comp_down,comp_down,centralMap_down,centralMap_down,Category.id_comp,Category.comp_id]
  · intro x
    simp only [comp_gauge,centralMap_down,centralMap_gauge,StructuredRegion.id_val,Region.point_id]
    exact hc _

include hc in
theorem central_inv_comm (g : G) : c⁻¹ * g = g * c⁻¹ := by
  simpa only [mul_inv_rev,inv_inv] using congrArg Inv.inv (hc g⁻¹).symm

def centralIso (A : RegionWithBundle action G) : A ≅ A where
  hom := centralMap c hc A
  inv := centralMap c⁻¹ (central_inv_comm c hc) A
  hom_inv_id := hom_ext (Category.id_comp _) (fun _ => inv_mul_cancel _)
  inv_hom_id := hom_ext (Category.id_comp _) (fun _ => mul_inv_cancel _)

variable (action) in
def central : 𝟭 (RegionWithBundle action G) ≅ 𝟭 _ :=
  NatIso.ofComponents (centralIso c hc) fun {_ _} f => centralMap_natural c hc f

@[simp] theorem central_app (A : RegionWithBundle action G) :
    (central action c hc).hom.app A = centralMap c hc A := rfl

theorem centralMap_square (hs : c * c = 1) (A : RegionWithBundle action G) :
    centralMap c hc A ≫ centralMap c hc A = 𝟙 A :=
  hom_ext (Category.id_comp _) (fun _ => hs)

variable (action) in
theorem central_square (hs : c * c = 1) :
    (central action c hc).hom ≫ (central action c hc).hom = 𝟙 _ :=
  NatTrans.ext (funext (centralMap_square c hc hs))

theorem central_ne_id (hne : c ≠ 1) (A : RegionWithBundle action G) (ha : A.support.Nonempty) :
    (central action c hc).hom.app A ≠ 𝟙 A := by
  obtain ⟨x,hx⟩ := ha
  intro h
  exact hne (congrArg (fun f : A ⟶ A => f.gauge ⟨x,hx⟩) h)

/-- The twist extends provided its action on every connected label
has been identified with this central automorphism. -/
theorem extends_of_central {C : Type*} [Groupoid C] {Φ : C ⥤ RegionWithBundle action G} {L : Type*}
    (K : OutgoingRegions.{z} Φ L) (hermitianData : Boundary.HermitianData C)
    (h : ∀ Y, Φ.map (hermitianData.twistIso.hom.app Y) = centralMap c hc (Φ.obj Y)) :
    TwistExtends K.restriction hermitianData :=
  K.extends_of_twist hermitianData (central action c hc) h

end Wormholes.Spatial.Germ.RegionWithBundle
