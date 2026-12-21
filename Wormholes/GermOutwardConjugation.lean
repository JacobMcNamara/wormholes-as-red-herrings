module

public import Wormholes.GermOutward

/-!
# Conjugation on bordisms with all components outgoing

Conjugating the identification A ≅ ∂M and using the comparison
from the conjugate of ∂M to ∂(M̄)
gives an identification Ā ≅ ∂(M̄). Naturality makes this construction
independent of the representative. Coherence gives involutivity.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory

universe u v w z

variable {Component : Type u} [Groupoid.{v} Component] {D : Type w} [Groupoid.{z} D]

/-- Conjugation on regions, compatible with the restriction
R to the boundary. The functor F conjugates the boundary. -/
structure RegionConjugation (R : D ⥤ Component) (F : Component ⥤ Component) where
  functor : D ⥤ D
  j2 : functor ⋙ functor = 𝟭 D
  hb : F ⋙ F = 𝟭 Component
  boundaryComparison : R ⋙ F ≅ functor ⋙ R
  coherence : ∀ X, F.map (boundaryComparison.hom.app X) ≫ boundaryComparison.hom.app (functor.obj X) =
    eqToHom (Functor.congr_obj hb (R.obj X)) ≫ R.map (eqToHom (Functor.congr_obj j2 X).symm)

namespace RegionConjugation

variable {R : D ⥤ Component} {F : Component ⥤ Component} (regionConjugation : RegionConjugation R F)
  {A B : Component}

def conj : OutgoingIsoClass R A → OutgoingIsoClass R (F.obj A) :=
  Quotient.map (fun p : Representative R A =>
    (⟨regionConjugation.functor.obj p.region, F.map p.boundaryIso ≫
      regionConjugation.boundaryComparison.hom.app p.region⟩ : Representative R (F.obj A)))
    (by
      rintro p q ⟨f, hf⟩
      refine ⟨regionConjugation.functor.map f, ?_⟩
      change (F.map p.boundaryIso ≫ regionConjugation.boundaryComparison.hom.app p.region) ≫
        R.map (regionConjugation.functor.map f) =
        F.map q.boundaryIso ≫ regionConjugation.boundaryComparison.hom.app q.region
      have hn : F.map (R.map f) ≫ regionConjugation.boundaryComparison.hom.app q.region =
          regionConjugation.boundaryComparison.hom.app p.region ≫
            R.map (regionConjugation.functor.map f) :=
            regionConjugation.boundaryComparison.hom.naturality f
      rw [Category.assoc, ← hn, ← Category.assoc, ← F.map_comp, hf])

theorem conj_present (region : D) (boundaryIso : A ⟶ R.obj region) :
    regionConjugation.conj (present region boundaryIso) =
      present (regionConjugation.functor.obj region) (F.map boundaryIso ≫
        regionConjugation.boundaryComparison.hom.app region) := rfl

theorem conj_relabelBoundary (u : A ⟶ B) (x : OutgoingIsoClass R A) :
    regionConjugation.conj (relabelBoundary u x) = relabelBoundary (F.map u) (regionConjugation.conj x) := by
  obtain ⟨region, boundaryIso, rfl⟩ := presentation x
  rw [relabelBoundary_present, conj_present, conj_present, relabelBoundary_present, F.map_comp, F.map_inv,
    Category.assoc]

theorem conj_conj (x : OutgoingIsoClass R A) :
    regionConjugation.conj (regionConjugation.conj x) = relabelBoundary (eqToHom (Functor.congr_obj
      regionConjugation.hb A).symm) x := by
  obtain ⟨region, boundaryIso, rfl⟩ := presentation x
  rw [conj_present, conj_present, relabelBoundary_present, inv_eqToHom]
  symm
  refine present_eq.mpr ⟨eqToHom (Functor.congr_obj regionConjugation.j2 region).symm, ?_⟩
  have hc : F.map (F.map boundaryIso) = eqToHom (Functor.congr_obj regionConjugation.hb A) ≫ boundaryIso ≫
      eqToHom (Functor.congr_obj regionConjugation.hb (R.obj region)).symm :=
    Functor.congr_hom regionConjugation.hb boundaryIso
  rw [F.map_comp, Category.assoc (F.map (F.map boundaryIso)), regionConjugation.coherence, hc]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem move_eqToHom_heq (h : A = B) (x : OutgoingIsoClass R A) :
    HEq (relabelBoundary (eqToHom h) x) x := by
  subst B
  exact heq_of_eq (relabelBoundary_id x)

theorem conj_conj_heq (x : OutgoingIsoClass R A) : HEq (regionConjugation.conj (regionConjugation.conj x))
    x := by
  rw [conj_conj]
  exact move_eqToHom_heq _ x

end RegionConjugation

end Wormholes.Spatial.Germ.Outward
