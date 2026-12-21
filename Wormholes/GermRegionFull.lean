module

public import Wormholes.GermRegionEtale
public import Wormholes.GermRegionPoints
public import Wormholes.GermRegionInclusion

/-!
# When the region is the entire ambient manifold

In this case a germ is determined by the map on points. For germs
of local diffeomorphisms an isomorphism therefore gives a global
diffeomorphism. The argument also applies to empty manifolds.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open CategoryTheory Filter Set
open scoped Topology Manifold ContDiff

universe v u

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)] {i j k : I}

section Points

variable {admissibility : Rule X} {hi : IsCompact (univ : Set (X i))} {hj : IsCompact (univ : Set (X j))}
  {hk : IsCompact (univ : Set (X k))}

def fullFun (a : piece admissibility univ hi ⟶ piece admissibility univ hj) : X i → X j :=
  fun x => (point a ⟨x,mem_univ x⟩).val

theorem fullFun_mk (p : Rep (piece admissibility univ hi) (piece admissibility univ hj)) (x : X i) :
    p.run x = some (fullFun (mk p) x) :=
  point_mk p ⟨x,mem_univ x⟩

theorem fullFun_injective : Function.Injective
    (fullFun : (piece admissibility univ hi ⟶ piece admissibility univ hj) → X i → X j) := by
  intro a b h
  obtain ⟨p,rfl⟩ := presentation a
  obtain ⟨q,rfl⟩ := presentation b
  apply mk_eq.mpr
  intro x _
  exact Eventually.of_forall fun y =>
    (fullFun_mk p y).trans ((congrArg some (congrFun h y)).trans (fullFun_mk q y).symm)

theorem fullFun_adm (a : piece admissibility univ hi ⟶ piece admissibility univ hj) (x : X i) :
    admissibility.adm (fullFun a) x := by
  obtain ⟨p,rfl⟩ := presentation a
  obtain ⟨f,ef,_,af⟩ := p.localMap x (mem_univ _)
  apply admissibility.congr af.self_of_nhds
  filter_upwards [ef] with y hy
  exact Option.some.inj (hy.symm.trans (fullFun_mk p y))

@[simp] theorem fullFun_id (x : X i) : fullFun (𝟙 (piece admissibility univ hi)) x = x :=
  congrArg Subtype.val (point_id (A := piece admissibility univ hi) ⟨x,mem_univ x⟩)

@[simp] theorem fullFun_comp (a : piece admissibility univ hi ⟶ piece admissibility univ hj)
    (b : piece admissibility univ hj ⟶ piece admissibility univ hk) (x : X i) :
    fullFun (a ≫ b) x = fullFun b (fullFun a x) :=
  congrArg Subtype.val (point_comp a b ⟨x,mem_univ x⟩)

end Points

variable {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace]
  {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace} [∀ i, ChartedSpace ModelSpace (X i)]
  (hi : IsCompact (univ : Set (X i))) (hj : IsCompact (univ : Set (X j)))

local notation "localDiffeomorphismRule" => Rule.etale smoothModel X

def fullMap (f : Diffeomorph smoothModel smoothModel (X i) (X j) ∞) :
    piece localDiffeomorphismRule univ hi ⟶ piece localDiffeomorphismRule univ hj :=
  Region.map f (fun _ _ => mem_univ _) fun _ _ => Eventually.of_forall f.isLocalDiffeomorph

@[simp] theorem fullFun_fullMap (f : Diffeomorph smoothModel smoothModel (X i) (X j) ∞) (x : X i) :
    fullFun (fullMap hi hj f) x = f x := by
  let p : Rep (piece localDiffeomorphismRule univ hi) (piece localDiffeomorphismRule univ hj) :=
    Rep.ofMap f (fun _ _ => mem_univ _) fun _ _ => Eventually.of_forall f.isLocalDiffeomorph
  exact Option.some.inj (fullFun_mk p x).symm

theorem fullMap_injective : Function.Injective (fullMap (smoothModel := smoothModel) hi hj) := by
  intro f g h
  apply Diffeomorph.ext
  intro x
  rw [← fullFun_fullMap hi hj f x, ← fullFun_fullMap hi hj g x, h]

def fullIso (f : Diffeomorph smoothModel smoothModel (X i) (X j) ∞) :
    piece localDiffeomorphismRule univ hi ≅ piece localDiffeomorphismRule univ hj where
  hom := fullMap hi hj f
  inv := fullMap hj hi f.symm
  hom_inv_id := by
    apply fullFun_injective
    funext x
    rw [fullFun_comp, fullFun_fullMap, fullFun_fullMap, f.symm_apply_apply, fullFun_id]
  inv_hom_id := by
    apply fullFun_injective
    funext x
    rw [fullFun_comp, fullFun_fullMap, fullFun_fullMap, f.apply_symm_apply, fullFun_id]

def fullDiffeomorph (e : piece localDiffeomorphismRule univ hi ≅ piece localDiffeomorphismRule univ hj) :
    Diffeomorph smoothModel smoothModel (X i) (X j) ∞ where
  toFun := fullFun e.hom
  invFun := fullFun e.inv
  left_inv x := by rw [← fullFun_comp, e.hom_inv_id, fullFun_id]
  right_inv x := by rw [← fullFun_comp, e.inv_hom_id, fullFun_id]
  contMDiff_toFun x := IsLocalDiffeomorphAt.contMDiffAt (fullFun_adm e.hom x)
  contMDiff_invFun y := IsLocalDiffeomorphAt.contMDiffAt (fullFun_adm e.inv y)

theorem full_iso (e : piece localDiffeomorphismRule univ hi ≅ piece localDiffeomorphismRule univ hj) :
    ∃ f : Diffeomorph smoothModel smoothModel (X i) (X j) ∞, e.hom = fullMap hi hj f := by
  refine ⟨fullDiffeomorph hi hj e,fullFun_injective ?_⟩
  funext x
  exact (fullFun_fullMap hi hj (fullDiffeomorph hi hj e) x).symm

end Wormholes.Spatial.Germ.Region
