module

public import Wormholes.IntrinsicParity
public import Wormholes.IntrinsicDimension

/-!
# The twist on a simple object is independent of its representative

Naturality of θ on bordisms extends to the Hilbert space of morphisms.
Suppose θ acts by c and d on two Hilbert–Schmidt projectors. A nonzero
morphism between their images implies c = d. This applies in particular
to two minimal projectors representing the same μ-sector.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps.{i} kets}
  (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction : PartitionFunction reflection)
    (gluing : boundaryOps.Gluing) (traceFolds : bordisms.TraceFolds)

/-- Naturality of θ extends from bordisms to the Hilbert space of morphisms. -/
theorem postUnitary_twist_natural_compose
    (hnat : ∀ (A B X : Obj) (f : bordisms.Hom A B) (g : bordisms.Hom X A),
      boundaryOps.post (boundaryOps.twist B) (bordisms.comp f g) = bordisms.comp f (boundaryOps.post
        (boundaryOps.twist A) g))
    {A B X : Obj} (a : bordisms.HSHom partitionFunction A B) (x : bordisms.HSHom partitionFunction X A) :
    ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.twist B)
      (compose partitionFunction traceFolds X A B a x) =
      compose partitionFunction traceFolds X A B a (ketBoundaryIsos.postUnitary partitionFunction X
        (boundaryOps.twist A) x) := by
  induction a using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, smul_apply, ha]
  | hket f =>
    induction x using (bordisms.homKernel partitionFunction X A).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul c x hx => simp only [map_smul, hx]
    | hket g =>
      rw [compose_ket, ketBoundaryIsos.postUnitary_ket, ketBoundaryIsos.postUnitary_ket, compose_ket, hnat]

include gluing in
/-- If θ acts by scalars on both projectors, a nonzero morphism between
their images forces those scalars to agree. Minimality is unnecessary. -/
theorem twist_scalar_eq_of_nonzero
    (hnat : ∀ (A B X : Obj) (f : bordisms.Hom A B) (g : bordisms.Hom X A),
      boundaryOps.post (boundaryOps.twist B) (bordisms.comp f g) = bordisms.comp f (boundaryOps.post
        (boundaryOps.twist A) g))
    {p q : ProjectorImage bordisms partitionFunction traceFolds} (f : p ⟶ q) (hf : f ≠ 0)
    (a : bordisms.HSHom partitionFunction p.obj p.obj) (ha : regularL partitionFunction traceFolds a =
      p.projector)
    (b : bordisms.HSHom partitionFunction q.obj q.obj) (hb : regularL partitionFunction traceFolds b =
      q.projector)
    {c d : ℂ}
    (hc : ketBoundaryIsos.postUnitary partitionFunction p.obj (boundaryOps.twist p.obj) a = c • a)
    (hd : ketBoundaryIsos.postUnitary partitionFunction q.obj (boundaryOps.twist q.obj) b = d • b) : c = d := by
  let u : bordisms.HSHom partitionFunction p.obj q.obj := f.val p.obj a
  have hu : regularL partitionFunction traceFolds u = f.val := ProjectorImage.regularL_apply_source f a ha
  have hune : u ≠ 0 := by
    intro hz
    apply hf
    apply Subtype.ext
    rw [← hu, hz]
    funext X
    simp [regularL]
  have hsource : compose partitionFunction traceFolds p.obj p.obj q.obj u a = u := by
    change regularL partitionFunction traceFolds u p.obj a = u
    rw [hu]
  have htarget : compose partitionFunction traceFolds p.obj q.obj q.obj b u = u := by
    change regularL partitionFunction traceFolds b p.obj u = u
    rw [hb]
    exact f.property.2.1 p.obj a
  have hcs : ketBoundaryIsos.postUnitary partitionFunction p.obj (boundaryOps.twist q.obj) u = c • u := by
    calc
      _ = ketBoundaryIsos.postUnitary partitionFunction p.obj (boundaryOps.twist q.obj)
          (compose partitionFunction traceFolds p.obj p.obj q.obj u a) := congrArg _ hsource.symm
      _ = compose partitionFunction traceFolds p.obj p.obj q.obj u
          (ketBoundaryIsos.postUnitary partitionFunction p.obj (boundaryOps.twist p.obj) a) :=
        ketBoundaryIsos.postUnitary_twist_natural_compose partitionFunction traceFolds hnat u a
      _ = _ := by rw [hc, map_smul, hsource]
  have hds : ketBoundaryIsos.postUnitary partitionFunction p.obj (boundaryOps.twist q.obj) u = d • u := by
    calc
      _ = ketBoundaryIsos.postUnitary partitionFunction p.obj (boundaryOps.twist q.obj)
          (compose partitionFunction traceFolds p.obj q.obj q.obj b u) := congrArg _ htarget.symm
      _ = compose partitionFunction traceFolds p.obj q.obj q.obj
          (ketBoundaryIsos.postUnitary partitionFunction q.obj (boundaryOps.twist q.obj) b) u :=
        ketBoundaryIsos.postUnitary_compose partitionFunction gluing traceFolds (boundaryOps.twist q.obj) b u
      _ = _ := by rw [hd, map_smul, smul_apply, htarget]
  exact smul_left_injective ℂ hune (hcs.symm.trans hds)

include gluing in
/-- Scalar twists agree under any isomorphism between projection objects
with nonzero source and represented endpoints; in particular under a
unitary isomorphism of minimal projections. -/
theorem twist_scalar_iso
    (hnat : ∀ (A B X : Obj) (f : bordisms.Hom A B) (g : bordisms.Hom X A),
      boundaryOps.post (boundaryOps.twist B) (bordisms.comp f g) = bordisms.comp f (boundaryOps.post
        (boundaryOps.twist A) g))
    {p q : ProjectorImage bordisms partitionFunction traceFolds} (hp : p.projector ≠ 0) (e : p ≅ q)
    (a : bordisms.HSHom partitionFunction p.obj p.obj) (ha : regularL partitionFunction traceFolds a =
      p.projector)
    (b : bordisms.HSHom partitionFunction q.obj q.obj) (hb : regularL partitionFunction traceFolds b =
      q.projector)
    {c d : ℂ}
    (hc : ketBoundaryIsos.postUnitary partitionFunction p.obj (boundaryOps.twist p.obj) a = c • a)
    (hd : ketBoundaryIsos.postUnitary partitionFunction q.obj (boundaryOps.twist q.obj) b = d • b) : c = d := by
  have hf : e.hom ≠ 0 := by
    intro hz
    apply hp
    have hid : (𝟙 p : p ⟶ p) = 0 := by rw [← e.hom_inv_id, hz]; simp
    exact congrArg (fun f : p ⟶ p => f.val) hid
  exact ketBoundaryIsos.twist_scalar_eq_of_nonzero partitionFunction gluing traceFolds hnat e.hom hf a ha b
    hb hc hd

variable
  (hinvol : ∀ (A X : Obj) (f : bordisms.Hom X A),
    boundaryOps.post (boundaryOps.twist A) (boundaryOps.post (boundaryOps.twist A) f) = f)
  (hnat : ∀ (A B X : Obj) (f : bordisms.Hom A B) (g : bordisms.Hom X A),
    boundaryOps.post (boundaryOps.twist B) (bordisms.comp f g) = bordisms.comp f (boundaryOps.post
      (boundaryOps.twist A) g))

include gluing hinvol hnat in
theorem exists_intrinsicTwistScalar (p : ProjectorImage bordisms partitionFunction traceFolds)
    (hp : p.IsMinimal) :
    ∃ c : ℂ, c ^ 2 = 1 ∧ ∀ (a : bordisms.HSHom partitionFunction p.obj p.obj),
      regularL partitionFunction traceFolds a = p.projector →
        ketBoundaryIsos.postUnitary partitionFunction p.obj (boundaryOps.twist p.obj) a = c • a := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hp
  obtain ⟨c, hc, hca⟩ := ketBoundaryIsos.sector_twist partitionFunction gluing traceFolds (hinvol p.obj)
    (hnat p.obj p.obj) hp a ha
  refine ⟨c, hc, ?_⟩
  intro b hb
  have hab := regularL_injective partitionFunction traceFolds cylinders (ha.trans hb.symm)
  simpa only [hab] using hca

/-- The intrinsic twist scalar of a minimal projection, defined solely from
its regular Hilbert representative. -/
def intrinsicTwistScalar (p : ProjectorImage bordisms partitionFunction traceFolds) (hp : p.IsMinimal) : ℂ :=
  (ketBoundaryIsos.exists_intrinsicTwistScalar partitionFunction gluing traceFolds hinvol hnat p hp).choose

theorem intrinsicTwistScalar_sq (p : ProjectorImage bordisms partitionFunction traceFolds) (hp : p.IsMinimal) :
    ketBoundaryIsos.intrinsicTwistScalar partitionFunction gluing traceFolds hinvol hnat p hp ^ 2 = 1 :=
  (ketBoundaryIsos.exists_intrinsicTwistScalar partitionFunction gluing traceFolds hinvol hnat p
    hp).choose_spec.1

theorem intrinsicTwistScalar_apply (p : ProjectorImage bordisms partitionFunction traceFolds) (hp : p.IsMinimal)
    (a : bordisms.HSHom partitionFunction p.obj p.obj) (ha : regularL partitionFunction traceFolds a =
      p.projector) :
    ketBoundaryIsos.postUnitary partitionFunction p.obj (boundaryOps.twist p.obj) a =
      ketBoundaryIsos.intrinsicTwistScalar partitionFunction gluing traceFolds hinvol hnat p hp • a :=
  (ketBoundaryIsos.exists_intrinsicTwistScalar partitionFunction gluing traceFolds hinvol hnat p
    hp).choose_spec.2 a ha

/-- Intrinsic parity is constant along every nonzero arrow between simple objects. -/
theorem intrinsicTwistScalar_eq_of_nonzero {p q : ProjectorImage bordisms partitionFunction traceFolds}
    (hp : p.IsMinimal) (hq : q.IsMinimal) (f : p ⟶ q) (hf : f ≠ 0) :
    ketBoundaryIsos.intrinsicTwistScalar partitionFunction gluing traceFolds hinvol hnat p hp =
      ketBoundaryIsos.intrinsicTwistScalar partitionFunction gluing traceFolds hinvol hnat q hq := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hp
  obtain ⟨b, hb⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hq
  exact ketBoundaryIsos.twist_scalar_eq_of_nonzero partitionFunction gluing traceFolds hnat f hf a ha b hb
    (ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction gluing traceFolds hinvol hnat p hp a ha)
    (ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction gluing traceFolds hinvol hnat q hq b hb)

/-- Unitary isomorphisms preserve intrinsic parity. The proof in fact
applies to every isomorphism in the projection category. -/
theorem intrinsicTwistScalar_iso {p q : ProjectorImage bordisms partitionFunction traceFolds}
    (hp : p.IsMinimal) (hq : q.IsMinimal) (e : p ≅ q) :
    ketBoundaryIsos.intrinsicTwistScalar partitionFunction gluing traceFolds hinvol hnat p hp =
      ketBoundaryIsos.intrinsicTwistScalar partitionFunction gluing traceFolds hinvol hnat q hq := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hp
  obtain ⟨b, hb⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hq
  exact ketBoundaryIsos.twist_scalar_iso partitionFunction gluing traceFolds hnat hp.2.1 e a ha b hb
    (ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction gluing traceFolds hinvol hnat p hp a ha)
    (ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction gluing traceFolds hinvol hnat q hq b hb)

end Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos
