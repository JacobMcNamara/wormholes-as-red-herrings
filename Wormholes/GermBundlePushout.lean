module

public import Wormholes.GermBundleRegion
public import Wormholes.GermClosedPairGlue
public import Wormholes.GermRegionPushout

/-!
# Pushouts of regions with 𝓧-structure carrying a discrete bundle

A pushout of the underlying regions with 𝓧-structure lifts when the two supports
are a closed cover with the specified intersection. After accounting
for the two attaching maps, the fiber maps agree on the intersection.
The closed cover detects their compatibility with local frames.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open CategoryTheory

universe u v w t
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
  {G : Type t} [Group G] {D A B Q : RegionWithBundle action G}

/-- Cancel the two changes of coordinates without commuting factors. -/
private theorem agree {a b i j f g : G} (e : i * f = j * g) (h : a * f = b * g) :
    a * i⁻¹ = b * j⁻¹ := by
  apply mul_right_cancel (b := i * f)
  rw [mul_assoc, inv_mul_cancel_left, e, mul_assoc, inv_mul_cancel_left, h]

private theorem points {T : RegionWithBundle action G} {i : A ⟶ Q} {z : Q.base ⟶ T.base}
    {a : A ⟶ T} (h : i.down ≫ z = a.down) (x : A.support) :
    Region.point z.val (Region.point i.down.val x) = Region.point a.down.val x := by
  rw [← Region.point_comp, ← StructuredRegion.comp_val, h]

theorem lift_pushout {f : D ⟶ A} {g : D ⟶ B} {i : A ⟶ Q} {j : B ⟶ Q}
    (h : IsPushout f.down g.down i.down j.down)
    (k : ClosedPair (Region.point f.down.val) (Region.point g.down.val)
      (Region.point i.down.val) (Region.point j.down.val))
    (e : f ≫ i = g ≫ j) : IsPushout f g i j := by
  apply Region.pushout_of_unique e
  intro T a b hab
  have hd : f.down ≫ a.down = g.down ≫ b.down := congrArg (fun r : D ⟶ T => r.down) hab
  obtain ⟨z,hl,hr⟩ := h.exists_desc a.down b.down hd
  obtain ⟨c,⟨cl,cr⟩,_⟩ := k.glue (fun x => a.gauge x * (i.gauge x)⁻¹)
    (fun y => b.gauge y * (j.gauge y)⁻¹) (fun d => agree
      (congrArg (fun r : D ⟶ Q => r.gauge d) e)
      (congrArg (fun r : D ⟶ T => r.gauge d) hab))
  have di (x : A.support) : c (Region.point i.down.val x) * i.gauge x = a.gauge x := by
    rw [cl, inv_mul_cancel_right]
  have dj (x : B.support) : c (Region.point j.down.val x) * j.gauge x = b.gauge x := by
    rw [cr, inv_mul_cancel_right]
  have hv : Q.bundle.Intertwines T.bundle (Region.point z.val) c := by
    intro q
    apply (k.eventually_iff q _).mpr
    constructor
    · rintro x rfl
      exact i.valid.descend a.valid (points hl) di x
    · rintro y rfl
      exact j.valid.descend b.valid (points hr) dj y
  refine ⟨⟨z,c,hv⟩,⟨hom_ext hl di,hom_ext hr dj⟩,?_⟩
  rintro v ⟨vl,vr⟩
  apply hom_ext
  · exact h.hom_ext ((congrArg (fun r : A ⟶ T => r.down) vl).trans hl.symm)
      ((congrArg (fun r : B ⟶ T => r.down) vr).trans hr.symm)
  · intro q
    rcases k.cover q with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact mul_right_cancel ((congrArg (fun r : A ⟶ T => r.gauge x) vl).trans (di x).symm)
    · exact mul_right_cancel ((congrArg (fun r : B ⟶ T => r.gauge y) vr).trans (dj y).symm)

end Wormholes.Spatial.Germ.RegionWithBundle
