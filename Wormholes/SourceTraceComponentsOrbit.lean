module

public import Wormholes.SourceTraceComponentsDescent
public import Wormholes.SourceSliceDescent
public import Wormholes.SourceGermChart

/-!
# Descending an 𝓧-preserving local diffeomorphism along a quotient

For each pair of points in one fiber choose a local change of
coordinates preserving the projection and the map being descended,
including their identifications of 𝓧-structures. Local injectivity
of the projection gives the required agreement on neighborhoods.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack

open CategoryTheory TopologicalSpace Wormholes.Spatial.Germ GermRep

universe u v h u' v'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {X Y Z T : sources.XManifold}

private theorem equal_near_point (q : X ⟶ Y) {l r : T ⟶ X}
    (h : l ≫ q = r ≫ q) {x : T.base.space} (e : l.base x = r.base x) :
    ∃ U : Opens T.base.space, x ∈ U ∧ enter T U ≫ l = enter T U ≫ r := by
  let d := q.base.etale (r.base x)
  let V := d.localInverse.target
  let U : Opens T.base.space := ⟨l.base.toFun ⁻¹' V ∩ r.base.toFun ⁻¹' V,
    (d.localInverse.open_target.preimage l.base.continuous).inter
      (d.localInverse.open_target.preimage r.base.continuous)⟩
  refine ⟨U,⟨?_,d.localInverse_mem_target⟩,?_⟩
  · change l.base x ∈ V
    rw [e]
    exact d.localInverse_mem_target
  have eq : (enter T U ≫ l) ≫ q = (enter T U ≫ r) ≫ q := by
    rw [Category.assoc,h,Category.assoc]
  have hb : (enter T U ≫ l).base = (enter T U ≫ r).base := by
    apply Spacetime.hom_ext
    intro y
    have he : q.base (l.base y.val) = q.base (r.base y.val) :=
      congrArg (fun a : part T U ⟶ Y => a.base y) eq
    exact (d.localInverse_left_inv y.property.1).symm.trans
      ((congrArg d.localInverse he).trans (d.localInverse_left_inv y.property.2))
  exact (factor_base _ q (enter T U ≫ r).base rfl).unique ⟨hb,eq⟩ ⟨rfl,rfl⟩

theorem descend_of_orbits (q : X ⟶ Y) (f : X ⟶ Z) (surj : Function.Surjective q.base.toFun)
    (orbit : ∀ x y, q.base x = q.base y →
      ∃ a : X ⟶ X, a.base x = y ∧ a ≫ q = q ∧ a ≫ f = f) :
    ∃! g : Y ⟶ Z, q ≫ g = f := by
  have pt (x y : X.base.space) (e : q.base x = q.base y) : f.base x = f.base y := by
    obtain ⟨a,rfl,_,ha⟩ := orbit x y e
    exact congrArg (fun s : X ⟶ Z => s.base x) ha.symm
  have test {T : sources.XManifold} (l r : T ⟶ X) (e : l ≫ q = r ≫ q) : l ≫ f = r ≫ f := by
    have local_eq (x : T.base.space) :
        ∃ U : Opens T.base.space, x ∈ U ∧ enter T U ≫ l ≫ f = enter T U ≫ r ≫ f := by
      obtain ⟨a,hx,hq,hf⟩ := orbit (l.base x) (r.base x)
        (congrArg (fun s : T ⟶ Y => s.base x) e)
      have h : (l ≫ a) ≫ q = r ≫ q := by rw [Category.assoc,hq,e]
      obtain ⟨U,hU,h'⟩ := equal_near_point q h hx
      exact ⟨U,hU,by rw [← Category.assoc _ r,← h',Category.assoc,Category.assoc,hf]⟩
    choose U hu he using local_eq
    apply hom_ext_of_cover (J := Spacetime.site smoothModel) (U := fun x => part T (U x))
      (fun x => enter T (U x)) _ _ he
    · exact (T.base.openFamily_mem_site_iff U).mpr fun x => ⟨x,hu x⟩
    · exact Spacetime.hom_ext fun x => pt _ _ (congrArg (fun s : T ⟶ Y => s.base x) e)
  let k := fun y => f.base (Function.surjInv surj y)
  have hk (x : X.base.space) : k (q.base x) = f.base x := pt _ _ (Function.surjInv_eq surj _)
  obtain ⟨g,⟨_,hg⟩,hu⟩ := glue_over_points (U := fun _ : Unit => X) (fun _ => q)
    (fun y => ⟨(),surj y⟩) k (fun _ => f) (fun _ => hk) (fun _ _ => test)
  refine ⟨g,hg (),fun z hz => hu z ⟨?_,fun _ => hz⟩⟩
  funext y
  obtain ⟨x,rfl⟩ := surj y
  exact (congrArg (fun s : X ⟶ Z => s.base x) hz).trans (hk x).symm

end Wormholes.Source.SmoothStack
