module

public import Wormholes.SourceGermClopen
public import Wormholes.SourceGermFullSum
public import Wormholes.SourceZeta

/-!
# A smooth structure and an 𝓧-structure on a fixed topological space K

To compare gluings as the charts vary, retain the points of K.
A representative is a closed 𝓧-manifold (M,x) and a homeomorphism
e : K ≃ M. Two representatives give the same class when there is an
𝓧-isomorphism carrying e(k) to e′(k) for every k. The homeomorphism
e serves only to identify points. One never pulls x back along e.

For each fixed smooth M, use the compact-open topology on the maps e
and the given topology on 𝓧(M). Take the final topology over all M.
`continuous_forget` proves continuity after forgetting e and passing
to ordinary 𝓧-isomorphism classes of closed manifolds.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ
open GermRep Set TopologicalSpace GeometricAmplitude
open scoped Topology

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

local notation "germOf" => Functor.obj (germs sources)


abbrev closedGermRep (m : sources.ClosedXManifold) := (wholeManifold sources).obj (sources.underlying m)

/-- A closed 𝓧-manifold with its points identified with K. -/
structure XManifoldOn (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) (K : Type u)
    [TopologicalSpace K] where
  data : sources.ClosedXManifold
  identifyPoints : K ≃ₜ (closedGermRep data).carrier

namespace XManifoldOn

variable {K : Type u} [TopologicalSpace K]

def same (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) (K : Type u) [TopologicalSpace K] :
    Setoid (XManifoldOn sources K) where
  r a b := ∃ e : (germs sources).obj (closedGermRep a.data) ≅ (germs sources).obj (closedGermRep b.data),
    ∀ k, point e.hom (a.identifyPoints k) = b.identifyPoints k
  iseqv := {
    refl := fun _ => ⟨Iso.refl _,fun _ => point_id _⟩
    symm := by
      rintro a b ⟨e,h⟩
      exact ⟨e.symm,fun k => by rw [← h,Iso.symm_hom,← point_comp,e.hom_inv_id,point_id]⟩
    trans := by
      rintro a b c ⟨e,h⟩ ⟨d,g⟩
      exact ⟨e ≪≫ d,fun k => by rw [Iso.trans_hom,point_comp,h,g]⟩ }

def Class (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) (K : Type u) [TopologicalSpace K] :=
  Quotient (same sources K)

def project (a : XManifoldOn sources K) : Class sources K := Quotient.mk _ a

theorem project_eq {a b : XManifoldOn sources K} :
    a.project = b.project ↔ ∃ e : germOf (closedGermRep a.data) ≅ germOf (closedGermRep b.data),
      ∀ k, point e.hom (a.identifyPoints k) = b.identifyPoints k := Quotient.eq

def forget : Class sources K → sources.ClosedIsoClass :=
  Quotient.lift (fun a : XManifoldOn sources K => sources.classOf a.data.1 a.data.2) (by
    rintro a b ⟨e,_⟩
    exact closed_class_unique (m := a.data) (n := b.data) (Iso.refl _) e)

@[simp] theorem forget_project (a : XManifoldOn sources K) :
    forget a.project = sources.classOf a.data.1 a.data.2 := rfl

abbrev PointIdentifications (K : Type u) [TopologicalSpace K] (M : CompactBase.{u} smoothModel) :=
  K ≃ₜ (univ : Set M.val.space)

@[instance_reducible] def pointTopology (K : Type u) [TopologicalSpace K] (M : CompactBase.{u} smoothModel) :
    TopologicalSpace (PointIdentifications K M) :=
  TopologicalSpace.induced (fun e : PointIdentifications K M =>
    (⟨e,e.continuous⟩ : C(K,↥(univ : Set M.val.space)))) inferInstance

def chart (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) (K : Type u) [TopologicalSpace K]
    (M : CompactBase.{u} smoothModel) (p : PointIdentifications K M × sources.XStructureOnClosed M) :
      Class sources K :=
  project ⟨⟨M,p.2⟩,p.1⟩

theorem onto (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) (K : Type u) [TopologicalSpace K] :
    Function.Surjective (evaluation (chart sources K)) := by
  intro c
  obtain ⟨a,rfl⟩ := Quotient.exists_rep (s := same sources K) c
  exact ⟨⟨a.data.1,a.identifyPoints,a.data.2⟩,rfl⟩

@[instance_reducible] def topology (structureTopology : sources.XStructureTopology) (K : Type u) [TopologicalSpace K] :
    TopologicalSpace (Class sources K) :=
  letI := pointTopology (smoothModel := smoothModel) K
  letI := structureTopology.onStructures
  finalTopology (chart sources K)

theorem continuous_forget (structureTopology : sources.XStructureTopology) (K : Type u) [TopologicalSpace K] :
    Continuous[topology structureTopology K,structureTopology.classes] (forget (sources := sources)
      (K := K)) := by
  let _ := pointTopology (smoothModel := smoothModel) K
  let _ := structureTopology.onStructures
  let _ := structureTopology.classes
  rw [topology,GeometricAmplitude.continuous_iff]
  intro M
  exact ((GeometricAmplitude.continuous_iff sources.classOf id).mp continuous_id M).comp (continuous_snd (X :=
    PointIdentifications K M) (Y := sources.XStructureOnClosed M))

end XManifoldOn
end Wormholes.Source.SmoothStack
