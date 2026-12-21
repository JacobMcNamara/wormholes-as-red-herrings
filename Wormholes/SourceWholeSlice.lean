module

public import Wormholes.SourceComponentEquiv
public import Wormholes.SourceWholeBoundary
public import Wormholes.SourceUnitaryStructure

/-!
# The boundary identification of a possibly disconnected spatial slice

An enumeration just changes the universe of the finite index set.
The underlying spatial germ never changes. A whole boundary can be identified by a single map even if its components have distinct Hermitian forms.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set Filter Wormholes.Spatial.Germ
open scoped Topology Manifold

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {d : ℕ} {sources : SmoothStack.{u,0,0,v',u'} (𝓡 d) descentLevel}

local notation "germOf" => Functor.obj (germs sources)

namespace Hypersurface
open Wormholes.Spatial

open Bordism

variable (S : Hypersurface sources)

abbrev Index := ULift.{w} (Fin (Nat.card S.Components))

def enumerate : S.Index.{u,v',u',w} ≃ S.Components :=
  Equiv.ulift.trans (Finite.equivFin S.Components).symm

/-- Reindexing the same connected components in any universe. -/
def byComponents : BoundaryUnion (fun i : S.Index.{u,v',u',w} => S.boundaryComponents (S.enumerate i)) where
  apex := S.toCoorientedGermRep
  leg i := S.leg (S.enumerate i)
  cover x := by
    obtain ⟨i,y,h⟩ := S.legs_cover x
    obtain ⟨j,hj⟩ := S.enumerate.{u,v',u',w}.surjective i
    subst i
    exact ⟨j,y,h⟩
  universal {U} f := by
    have h (j : S.Components) : ∃ m : germOf (S.boundaryComponents j).germRep ⟶ U,
        ∀ i (e : S.enumerate i = j), eqToHom (congrArg (fun k => germOf (S.boundaryComponents k).germRep) e) ≫
          m = f i := by
      obtain ⟨i,rfl⟩ := S.enumerate.{u,v',u',w}.surjective j
      refine ⟨f i,?_⟩
      intro l e
      obtain rfl := S.enumerate.injective e
      rw [eqToHom_refl,Category.id_comp]
    choose g hg using h
    have hgf (i) : g (S.enumerate i) = f i := by
      simpa only [eqToHom_refl,Category.id_comp] using hg _ i rfl
    refine ⟨S.decomposition.desc g,fun i => (S.decomposition.leg_desc _ _).trans (hgf i),?_⟩
    intro m hm
    apply S.decomposition.ext
    intro j
    obtain ⟨i,rfl⟩ := S.enumerate.{u,v',u',w}.surjective j
    exact (hm i).trans ((hgf i).symm.trans (S.decomposition.leg_desc _ _).symm)
  future f := by
    rw [S.omits_iff]
    constructor
    · exact fun h i => h (S.enumerate i)
    · intro h j
      obtain ⟨i,rfl⟩ := S.enumerate.{u,v',u',w}.surjective j
      exact h i
  past f := by
    rw [S.omits_iff]
    constructor
    · exact fun h i => h (S.enumerate i)
    · intro h j
      obtain ⟨i,rfl⟩ := S.enumerate.{u,v',u',w}.surjective j
      exact h i

variable (unitaryStructure : UnitaryStructure.{u,0,0,v',u',w} sources (halfSpace d))

/-- The form is chosen component by component and fixes the whole spatial slice. -/
abbrev HermitianStructures := ∀ i : S.Components, {r // unitaryStructure.hermitian.allowed (S.slice i) r}

variable {unitaryStructure S}

def boundary (r : S.HermitianStructures unitaryStructure) : unitaryStructure.Boundaries where
  Index := S.Index.{u,v',u',w}
  piece i := ⟨S.slice (S.enumerate i),(r (S.enumerate i)).val,(r (S.enumerate i)).property⟩

def asFamily (r : S.HermitianStructures unitaryStructure) : BoundaryUnion (Bordism.boundaryComponents
    unitaryStructure.forgetHermitian (boundary r)) := S.byComponents

theorem same_face (r : S.HermitianStructures unitaryStructure) : (asFamily r).apex = S.toCoorientedGermRep := rfl

/-- The map of the entire boundary remembers precisely the same data. -/
def fillings (r : S.HermitianStructures unitaryStructure) : Filling unitaryStructure.forgetHermitian
    (boundary r) ≃ WholeFilling S.toCoorientedGermRep :=
  wholeEquiv (asFamily r)

end Hypersurface
end Wormholes.Source.SmoothStack.GermRep
