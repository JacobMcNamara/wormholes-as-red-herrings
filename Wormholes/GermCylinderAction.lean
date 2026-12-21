module

public import Wormholes.GermProductCylinder
public import Wormholes.GermMapBoundaryIdentifications

/-!
# Changing the boundary identifications in (3.22)

Changing the identification with B in both cylinders A → B and B → D
leaves the gluing isomorphism and the resulting cylinder unchanged.
Here θ is a natural automorphism on the groupoid of spatial manifolds.
The statement for general bordisms belongs to (3.23)–(3.24).
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Filter
open scoped Topology

open CategoryTheory BordismRep

universe u v

variable {Component : Type u} [Groupoid.{v} Component] {A B D E : Component}

def pre (u : A ⟶ D) (x : BoundaryIdentificationClass A B) : BoundaryIdentificationClass D B :=
    exchangeEnds (post u (exchangeEnds x))

theorem pre_present (u : A ⟶ D) (p : BoundaryIdentifications A B) :
    pre u (present p) = present ⟨p.representative,inv u ≫ p.incomingIso,p.outgoingIso⟩ := by
  rw [pre, exchangeEnds_present, post_present, exchangeEnds_present]
  rfl

theorem compare_pre (u : A ⟶ D) (x : BoundaryIdentificationClass A B) :
    compareEnds D B (pre u x) = inv u ≫ compareEnds A B x := by
  simp [pre, compare_exchangeEnds, compare_post]

theorem pre_post (u : A ⟶ D) (v : B ⟶ E) (x : BoundaryIdentificationClass A B) :
    pre u (post v x) = post v (pre u x) := by
  apply (compareEnds _ _).injective
  simp [compare_pre, compare_post]

theorem relabel_gluingIso (u : B ⟶ E) (p : BoundaryIdentifications A B) (q : BoundaryIdentifications B D) :
    gluingIso (⟨p.representative,p.incomingIso,inv u ≫ p.outgoingIso⟩ : BoundaryIdentifications A E)
      (⟨q.representative,inv u ≫ q.incomingIso,q.outgoingIso⟩ : BoundaryIdentifications E D) =
        gluingIso p q := by
  simp [gluingIso]

theorem relabel_join (u : B ⟶ E) (p : BoundaryIdentifications A B) (q : BoundaryIdentifications B D) :
    join (⟨p.representative,p.incomingIso,inv u ≫ p.outgoingIso⟩ : BoundaryIdentifications A E)
      (⟨q.representative,inv u ≫ q.incomingIso,q.outgoingIso⟩ : BoundaryIdentifications E D) = join p q := by
  simp only [join, relabel_gluingIso]

theorem glue_relabel (u : B ⟶ E) (x : BoundaryIdentificationClass A B) (y : BoundaryIdentificationClass B D) :
    glue (post u x) (pre u y) = glue x y := by
  obtain ⟨p,rfl⟩ := presentation x
  obtain ⟨q,rfl⟩ := presentation y
  rw [post_present, pre_present, glue_present, relabel_join, glue_present]

theorem glue_post (v : D ⟶ E) (x : BoundaryIdentificationClass A B) (y : BoundaryIdentificationClass B D) :
    glue x (post v y) = post v (glue x y) := by
  apply (compareEnds _ _).injective
  simp [compare_glue, compare_post]

theorem pre_straight (u : A ⟶ B) :
    pre u (present (basic (𝟙 A))) = post (inv u) (present (basic (𝟙 B))) := by
  apply (compareEnds _ _).injective
  simp [compare_pre, compare_post, compare_present, boundaryIso_basic]

theorem twist_natural (θ : 𝟭 Component ≅ 𝟭 Component) (x : BoundaryIdentificationClass A B) :
    post (θ.hom.app B) x = pre (θ.inv.app A) x := by
  apply (compareEnds _ _).injective
  have hi : inv (θ.inv.app A) = θ.hom.app A := by
    rw [← cancel_epi (θ.inv.app A), IsIso.hom_inv_id, θ.inv_hom_id_app]
  rw [compare_post, compare_pre, hi]
  exact θ.hom.naturality (compareEnds A B x)

theorem twist_both (θ : 𝟭 Component ≅ 𝟭 Component) (x : BoundaryIdentificationClass A B) :
    pre (θ.hom.app A) (post (θ.hom.app B) x) = x := by
  apply (compareEnds _ _).injective
  rw [compare_pre, compare_post]
  have h : compareEnds A B x ≫ θ.hom.app B = θ.hom.app A ≫ compareEnds A B x :=
    θ.hom.naturality _
  erw [h, IsIso.inv_hom_id_assoc]
  rfl

namespace ProductCylinder

def reindex (u : A ⟶ D) (x : ProductCylinder A B) : ProductCylinder D B :=
  (x.reversed.relabel u).reversed

theorem follow_relabel (u : B ⟶ E) (x : ProductCylinder A B) (y : ProductCylinder B D) :
    (x.relabel u).follow (y.reindex u) = x.follow y :=
  ext rfl (congrArg (compareEnds _ _) (glue_relabel u x.boundary y.boundary))

theorem simultaneous_twist (θ : 𝟭 Component ≅ 𝟭 Component) (x : ProductCylinder A B) :
    (x.relabel (θ.hom.app B)).reindex (θ.hom.app A) = x :=
  ext rfl (congrArg (compareEnds _ _) (twist_both θ x.boundary))

end ProductCylinder

end Wormholes.Spatial.Germ.Cylinder
