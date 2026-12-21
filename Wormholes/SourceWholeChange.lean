module

public import Wormholes.SourceWholeSlice

/-!
# Relabeling all the components in an arbitrary universe

The whole isomorphism of cooriented germs gives a relabeling with
the same effect on every inclusion of a component, independently of
the enumeration chosen for the finite boundary.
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

variable {S T : Hypersurface sources}

def listed (S : Hypersurface sources) : Boundary.{w} (Slice sources (halfSpace d)) :=
  ⟨S.Index.{u,v',u',w},fun i => S.slice (S.enumerate i)⟩

def componentLeg (S : Hypersurface sources) (i : S.listed.{u,v',u',w}.Index) :
    germOf (S.listed.piece i).germRep ⟶ germOf S.germRep :=
  S.leg (S.enumerate i)

namespace XIso
variable (e : S.XIso T)

def listedXIso : S.listed.{u,v',u',w} ⟶ T.listed :=
  ⟨(S.enumerate.trans e.permutation).trans T.enumerate.symm,fun i =>
    (e.restricted (S.enumerate i)).choose ≪≫
      eqToIso (congrArg T.slice (T.enumerate.{u,v',u',w}.apply_symm_apply (e.permutation (S.enumerate i))).symm)⟩

local notation "forgetArrow" => Slice.forget sources (halfSpace d)

private theorem transport_leg (T : Hypersurface sources) (i j : T.Components) (k : i = j) :
    (forgetArrow).map (eqToIso (congrArg T.slice k)).hom ≫ T.leg j = T.leg i := by
  subst j
  exact Category.id_comp _

theorem listedXIso_spec (i : S.listed.{u,v',u',w}.Index) :
    (forgetArrow).map (e.listedXIso.onPiece i).hom ≫ T.componentLeg (e.listedXIso.indexEquiv i) =
      S.componentLeg i ≫ e.iso.hom := by
  have h := transport_leg T _ _
    (T.enumerate.{u,v',u',w}.apply_symm_apply (e.permutation (S.enumerate i))).symm
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun a => (forgetArrow).map (e.restricted (S.enumerate i)).choose.hom ≫ a) h).trans
      (e.relabel_spec (S.enumerate i)))

end XIso
end Hypersurface
end Wormholes.Source.SmoothStack.GermRep
