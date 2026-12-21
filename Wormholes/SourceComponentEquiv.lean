module

public import Wormholes.SourceComponentChange

/-!
# Disjoint decomposition preserves the entire isomorphism groupoid

A permutation with component isomorphisms pastes to a unique
isomorphism of the original disconnected germs. The correspondence
respects identities and composition.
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

variable {S T W : Hypersurface sources}
local notation "forgetArrow" => Slice.forget sources (halfSpace d)

def assembleMap (u : S.componentBoundary ⟶ T.componentBoundary) : germOf S.germRep ⟶ germOf T.germRep :=
  S.decomposition.desc fun i => (forgetArrow).map (u.onPiece i).hom ≫ T.leg (u.indexEquiv i)

theorem leg_assemble (u : S.componentBoundary ⟶ T.componentBoundary) (i : S.Components) :
    S.leg i ≫ assembleMap u = (forgetArrow).map (u.onPiece i).hom ≫ T.leg (u.indexEquiv i) :=
  S.decomposition.leg_desc _ i

theorem assemble_id (S : Hypersurface sources) : assembleMap (𝟙 S.componentBoundary) = 𝟙 _ := by
  apply S.decomposition.ext
  intro i
  change S.leg i ≫ assembleMap _ = S.leg i ≫ 𝟙 _
  rw [leg_assemble,Category.comp_id]
  exact Category.id_comp _

theorem assemble_comp (u : S.componentBoundary ⟶ T.componentBoundary) (v : T.componentBoundary ⟶
    W.componentBoundary) :
    assembleMap (u ≫ v) = assembleMap u ≫ assembleMap v := by
  apply S.decomposition.ext
  intro i
  change S.leg i ≫ assembleMap _ = S.leg i ≫ assembleMap _ ≫ assembleMap _
  rw [leg_assemble,← Category.assoc,leg_assemble]
  erw [Category.assoc _ _ (assembleMap v),leg_assemble v]
  exact Category.assoc _ _ _

def assemble (u : S.componentBoundary ⟶ T.componentBoundary) : S.XIso T where
  iso := {
    hom := assembleMap u
    inv := assembleMap (Groupoid.inv u)
    hom_inv_id := by rw [← assemble_comp,Groupoid.comp_inv,assemble_id]
    inv_hom_id := by rw [← assemble_comp,Groupoid.inv_comp,assemble_id] }
  future := by
    apply (S.carries_iff T _ _ _).mpr
    intro i
    change CarriesSide (S.leg i ≫ assembleMap u) _ _
    rw [leg_assemble]
    exact (Slice.carries_future _).comp (T.leg_carries _ _)
  past := by
    apply (S.carries_iff T _ _ _).mpr
    intro i
    change CarriesSide (S.leg i ≫ assembleMap u) _ _
    rw [leg_assemble]
    exact (Slice.carries_past _).comp (T.leg_carries _ _)

theorem assemble_injective : Function.Injective (assemble (S := S) (T := T)) := by
  intro u v h
  have k : assembleMap u = assembleMap v := congrArg (fun a => a.iso.hom) h
  have r (i : S.Components) :
      (forgetArrow).map (u.onPiece i).hom ≫ T.leg (u.indexEquiv i) =
        (forgetArrow).map (v.onPiece i).hom ≫ T.leg (v.indexEquiv i) := by
    rw [← leg_assemble,← leg_assemble,k]
  have e : u.indexEquiv = v.indexEquiv := by
    ext i
    apply T.piece_inj
    erw [← T.leg_image,← T.leg_image,← spatialImage_pre_iso ((forgetArrow).mapIso (u.onPiece i)),
      ← spatialImage_pre_iso ((forgetArrow).mapIso (v.onPiece i)) (T.leg (v.indexEquiv i))]
    exact congrArg spatialImage (r i)
  rcases u with ⟨eu,a⟩
  rcases v with ⟨ev,b⟩
  change eu = ev at e
  subst ev
  apply Boundary.ComponentwiseIso.ext_onPiece
  intro i
  have : Mono (T.leg (eu i)) := sub_mono (T.subset _)
  exact Iso.ext ((forgetArrow).map_injective ((cancel_mono (T.leg (eu i))).mp (r i)))

def xIsoEquiv (S T : Hypersurface sources) : (S.componentBoundary ⟶ T.componentBoundary) ≃ S.XIso T where
  toFun := assemble
  invFun := XIso.relabel
  left_inv u := by
    apply assemble_injective
    apply XIso.ext
    apply S.decomposition.ext
    intro i
    exact (leg_assemble _ i).trans ((assemble u).relabel_spec i)
  right_inv e := by
    apply XIso.ext
    apply S.decomposition.ext
    intro i
    exact (leg_assemble _ i).trans (e.relabel_spec i)

end Hypersurface
end Wormholes.Source.SmoothStack.GermRep
