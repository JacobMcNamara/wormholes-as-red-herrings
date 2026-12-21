module

public import Wormholes.GermBundleGerms

/-!
# Composition of the ambient representatives

Compose the base maps on their common domain and multiply the
fiber coordinates in their action order. These formulas represent
the identity and composition in the covered category.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle.Rep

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

def identity (U : Frames A) : Rep U U where
  down := Region.Rep.ident _
  xStructure := action.identity _ _
  gauge _ := 1
  valid := fun _ _ => Eventually.of_forall fun _ => (mul_one _).trans (one_mul _).symm

def comp (p : Rep U V) (q : Rep V W) : Rep U W where
  down := p.down.comp q.down
  xStructure := by rw [← Region.mk_comp,action.comp,q.xStructure,p.xStructure]
  gauge x := (p.down.run x).elim 1 q.gauge * p.gauge x
  valid := by
    intro x hx
    obtain ⟨f,e,hf,k⟩ := p.down.localMap x hx
    filter_upwards [e,p.valid x hx,(admissibility.continuous k.self_of_nhds).tendsto.eventually
      (q.valid (f x) hf)] with y ey h g
    unfold Frames.along at h
    rw [e.self_of_nhds,ey] at h
    change V.chart (f x) (f y) * p.gauge x = p.gauge y * U.chart x y at h
    unfold Frames.along
    dsimp only [Region.Rep.comp]
    rw [e.self_of_nhds,ey]
    change W.along q.down (f x) (f y) * (q.gauge (f x) * p.gauge x) =
      q.gauge (f y) * p.gauge y * U.chart x y
    rw [← mul_assoc,g,mul_assoc,h,mul_assoc]

theorem toHom_identity (U : Frames A) : (identity U).toHom = 𝟙 A :=
  hom_ext (StructuredRegion.hom_ext rfl) fun _ => rfl

theorem toHom_comp (p : Rep U V) (q : Rep V W) :
    (p.comp q).toHom = p.toHom ≫ q.toHom := by
  refine hom_ext (StructuredRegion.hom_ext rfl) ?_
  intro x
  change (p.down.run x.val).elim 1 q.gauge * p.gauge x.val =
    q.gauge (Region.point (Region.mk p.down) x).val * p.gauge x.val
  rw [Region.point_mk]
  rfl

theorem Agree.comp {p p' : Rep U V} {q q' : Rep V W} (h : p.Agree p') (k : q.Agree q') :
    (p.comp q).Agree (p'.comp q') := by
  rw [← toHom_eq_iff,toHom_comp,toHom_comp,(toHom_eq_iff p p').mpr h,(toHom_eq_iff q q').mpr k]

theorem equiv_comp [T2Space A.Points] [RegularSpace A.Points]
    [T2Space B.Points] [RegularSpace B.Points] (p : Rep U V) (q : Rep V W) :
    equiv U W (Quotient.mk _ (p.comp q)) =
      equiv U V (Quotient.mk _ p) ≫ equiv V W (Quotient.mk _ q) := toHom_comp _ _

end Wormholes.Spatial.Germ.RegionWithBundle.Rep
