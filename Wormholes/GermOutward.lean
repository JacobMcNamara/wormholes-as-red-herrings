module

public import Wormholes.GermBordismRep

/-!
# Bordisms with a specified outgoing boundary

D is the groupoid of regions, C the groupoid of boundaries and
R : D ⥤ C restriction to the boundary. An object M of D together
with an identification A ≅ ∂M represents a bordism ∅ ⟶ A.
`OutgoingIsoClass` is its isomorphism class relative to A.

For u : A ≅ B we obtain a bordism ∅ ⟶ B by precomposing the
boundary identification with u⁻¹. The class is fixed by an
automorphism of A precisely when the automorphism extends over M.
This is the criterion used for naturality of the twist in §3.2.1.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory

universe u v w z

variable {Component : Type u} [Groupoid.{v} Component] {D : Type w} [Groupoid.{z} D]

/-- A region together with an identification of its boundary with A. -/
structure Representative (R : D ⥤ Component) (A : Component) where
  region : D
  boundaryIso : A ⟶ R.obj region

variable {R : D ⥤ Component} {A B F : Component}

def relation (R : D ⥤ Component) (A : Component) : Setoid (Representative R A) where
  r p q := ∃ f : p.region ⟶ q.region, p.boundaryIso ≫ R.map f = q.boundaryIso
  iseqv := by
    constructor
    · exact fun p => ⟨𝟙 p.region, by simp⟩
    · rintro p q ⟨f, hf⟩
      exact ⟨inv f, by rw [← hf, Category.assoc, ← R.map_comp]; simp⟩
    · rintro p q r ⟨f, hf⟩ ⟨g, hg⟩
      exact ⟨f ≫ g, by rw [R.map_comp, ← Category.assoc, hf, hg]⟩

/-- Isomorphism classes of representatives, fixing the boundary A. -/
def OutgoingIsoClass (R : D ⥤ Component) (A : Component) := Quotient (relation R A)

def present (region : D) (boundaryIso : A ⟶ R.obj region) : OutgoingIsoClass R A :=
  Quotient.mk (relation R A) ⟨region, boundaryIso⟩

theorem presentation (x : OutgoingIsoClass R A) :
    ∃ (region : D) (boundaryIso : A ⟶ R.obj region), present region boundaryIso = x := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  exact ⟨p.region, p.boundaryIso, rfl⟩

theorem present_eq {region region' : D} {boundaryIso : A ⟶ R.obj region} {boundaryIso' : A ⟶ R.obj region'} :
    present region boundaryIso = present region' boundaryIso' ↔ ∃ f : region ⟶ region', boundaryIso ≫ R.map f =
      boundaryIso' :=
  ⟨Quotient.exact, @Quotient.sound _ (relation R A) ⟨region, boundaryIso⟩ ⟨region', boundaryIso'⟩⟩

/-- Precompose the identification A ≅ ∂M with u : B ≅ A. -/
def precomposeBoundary (u : B ⟶ A) : OutgoingIsoClass R A → OutgoingIsoClass R B :=
  Quotient.map (fun p : Representative R A => (⟨p.region, u ≫ p.boundaryIso⟩ : Representative R B))
    (by
      rintro p q ⟨f, hf⟩
      exact ⟨f, by change (u ≫ p.boundaryIso) ≫ R.map f = u ≫ q.boundaryIso; rw [Category.assoc, hf]⟩)

theorem precomposeBoundary_present (u : B ⟶ A) (region : D) (boundaryIso : A ⟶ R.obj region) :
    precomposeBoundary u (present region boundaryIso) = present region (u ≫ boundaryIso) := rfl

/-- Postcomposition by u : A ≅ B changes A ≅ ∂M to B ≅ ∂M
by precomposition with u⁻¹. -/
def relabelBoundary (u : A ⟶ B) : OutgoingIsoClass R A ≃ OutgoingIsoClass R B where
  toFun := precomposeBoundary (inv u)
  invFun := precomposeBoundary u
  left_inv x := by
    obtain ⟨region, boundaryIso, rfl⟩ := presentation x
    simp [precomposeBoundary_present]
  right_inv x := by
    obtain ⟨region, boundaryIso, rfl⟩ := presentation x
    simp [precomposeBoundary_present]

theorem relabelBoundary_present (u : A ⟶ B) (region : D) (boundaryIso : A ⟶ R.obj region) :
    relabelBoundary u (present region boundaryIso) = present region (inv u ≫ boundaryIso) := rfl

theorem relabelBoundary_id (x : OutgoingIsoClass R A) : relabelBoundary (𝟙 A) x = x := by
  obtain ⟨region, boundaryIso, rfl⟩ := presentation x
  simp [relabelBoundary_present]

theorem relabelBoundary_comp (u : A ⟶ B) (v : B ⟶ F) (x : OutgoingIsoClass R A) :
    relabelBoundary v (relabelBoundary u x) = relabelBoundary (u ≫ v) x := by
  obtain ⟨region, boundaryIso, rfl⟩ := presentation x
  simp [relabelBoundary_present]

/-- A boundary automorphism fixes a bordism exactly when
it extends to an automorphism of the representative. -/
theorem relabelBoundary_fixed_iff (region : D) (boundaryIso : A ⟶ R.obj region) (u : A ⟶ A) :
    relabelBoundary u (present region boundaryIso) = present region boundaryIso ↔
      ∃ f : region ⟶ region, boundaryIso ≫ R.map f ≫ inv boundaryIso = u := by
  rw [relabelBoundary_present, present_eq]
  refine exists_congr fun f => ?_
  conv_rhs => rw [← cancel_mono boundaryIso]
  conv_lhs => rw [← cancel_epi u]
  simp

end Wormholes.Spatial.Germ.Outward
