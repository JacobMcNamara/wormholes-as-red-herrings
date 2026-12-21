module

public import WStar.NormalDensity
public import Wormholes.BUCanonicalFunctor
public import Wormholes.BURegularAction

/-!
# Testing normal linear maps on bordisms

The canonical functor sends N : A → B to `ofBordism` N in 𝒞_BU.
Its continuous linear extension to the Hilbert space of morphisms
is `ofHSHom`. If f : A → B is in the double commutant, then
f ∘ C_A(β) is in this image for β > 0. The cylinders converge
to the identity, so normal linear maps agreeing on bordisms agree
on every f.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} (cylinders : bordisms.CylinderSemigroup) {A B : Obj}

attribute [local instance] boundaryHomGroup boundaryHomSpace
attribute [local irreducible] CBU.instCategory embedding presentation

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

abbrev boundary (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (A : Obj) : CBU.{w} bordisms partitionFunction traceFolds :=
  embedding.obj ⟨A⟩

def ofBordism (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (f : bordisms.Hom A B) :
    boundary.{w} partitionFunction traceFolds A ⟶ boundary.{w} partitionFunction traceFolds B :=
  embedding.map (X := ⟨A⟩) (Y := ⟨B⟩) (vNOfHS partitionFunction traceFolds (bordisms.ket partitionFunction f))

local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)

/-- The canonical continuous linear map from the Hilbert space of morphisms to the morphisms in 𝒞_BU. -/
def ofHSHom (A B : Obj) :
    bordisms.HSHom partitionFunction A B →L[ℂ] (embedding.{w}.obj d[A] ⟶ embedding.{w}.obj d[B]) :=
  (boundaryHomEquiv.{w} d[A] d[B]).toLinearIsometry.toContinuousLinearMap.comp
    (regularHom (partitionFunction := partitionFunction) (traceFolds := traceFolds) A B)

theorem ofHSHom_ket (f : bordisms.Hom A B) :
    ofHSHom.{w} (partitionFunction := partitionFunction) (traceFolds := traceFolds) A B (bordisms.ket
      partitionFunction f) = ofBordism.{w} partitionFunction traceFolds f := rfl

theorem ofHSHom_multiplier (x : bordisms.HSHom partitionFunction A A) (f : d[A] ⟶ d[B]) :
    ofHSHom.{w} (partitionFunction := partitionFunction) (traceFolds := traceFolds) A B (f.val A x) =
      ofHSHom.{w} (partitionFunction := partitionFunction) (traceFolds := traceFolds) A A x ≫
        embedding.{w}.map f := by
  change embedding.{w}.map (X := d[A]) (Y := d[B]) (vNOfHS partitionFunction traceFolds (f.val A x)) =
    embedding.{w}.map (X := d[A]) (Y := d[A]) (vNOfHS partitionFunction traceFolds x) ≫ embedding.{w}.map f
  rw [← Functor.map_comp]
  exact congrArg embedding.map (Subtype.ext (multiplier_regularL_family partitionFunction traceFolds f.property
    x))

theorem ofBordism_cylinder (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (cylinders : bordisms.CylinderSemigroup) (A : Obj) :
    Tendsto (fun t => presentation.weak (ofBordism.{w} partitionFunction traceFolds (cylinders.cyl A t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (presentation.weak (𝟙 (boundary.{w} partitionFunction traceFolds A)))) :=
  canonicalFunctor_nondegenerate.{w} partitionFunction traceFolds cylinders A

attribute [local irreducible] ofHSHom ofBordism

variable {T : Type*} [AddCommGroup T] [Module ℂ T] [Norm T] (dual : WStar.Duality T)
  (u v : (boundary.{w} partitionFunction traceFolds A ⟶ boundary.{w} partitionFunction traceFolds B) →ₗ[ℂ] T)
  (hu : (presentation.hom (boundary.{w} partitionFunction traceFolds A)
    (boundary.{w} partitionFunction traceFolds B)).Normal dual u)
  (hv : (presentation.hom (boundary.{w} partitionFunction traceFolds A)
    (boundary.{w} partitionFunction traceFolds B)).Normal dual v)
  (he : ∀ f : bordisms.Hom A B, u (ofBordism.{w} partitionFunction traceFolds f) =
    v (ofBordism.{w} partitionFunction traceFolds f))

include hu hv he

theorem ofHSHom_ext (x : bordisms.HSHom partitionFunction A B) :
    u (ofHSHom.{w} (traceFolds := traceFolds) A B x) = v (ofHSHom.{w} (traceFolds := traceFolds) A B x) := by
  refine hu.eq_of_dense_span hv (ofHSHom.{w} (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds) A B)
    (bordisms.homKernel partitionFunction A B).dense_span_ket ?_ x
  rintro _ ⟨f, rfl⟩
  change u (ofHSHom.{w} (traceFolds := traceFolds) A B (bordisms.ket partitionFunction f)) =
    v (ofHSHom.{w} (traceFolds := traceFolds) A B (bordisms.ket partitionFunction f))
  rw [ofHSHom_ket]
  exact he f

omit hu hv he in
theorem ofBordism_approx (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (cylinders : bordisms.CylinderSemigroup) (A B : Obj) (f : boundary.{w} partitionFunction traceFolds A ⟶
      boundary.{w} partitionFunction traceFolds B) :
    Tendsto (fun t => presentation.weak (ofBordism.{w} partitionFunction traceFolds (cylinders.cyl A t) ≫ f))
      (𝓝[>] (0 : ℝ)) (𝓝 (presentation.weak f)) := by
  have h := (presentation.postcomp f).tendsto (ofBordism_cylinder.{w} partitionFunction traceFolds cylinders A)
  rw [Category.id_comp] at h
  exact h

include cylinders in
theorem ext_of_bordisms (f : boundary.{w} partitionFunction traceFolds A ⟶ boundary.{w} partitionFunction
    traceFolds B) :
    u f = v f := by
  apply dual.weak.injective
  have h := ofBordism_approx partitionFunction traceFolds cylinders A B f
  apply tendsto_nhds_unique (hu.tendsto h)
  refine (hv.tendsto h).congr' (Eventually.of_forall fun t => ?_)
  apply congrArg dual.weak
  obtain ⟨g, eg⟩ := embedding.{w}.map_surjective (X := d[A]) (Y := d[B]) f
  have eq := ofHSHom_ext dual u v hu hv he (g.val A (bordisms.ket partitionFunction (cylinders.cyl A t)))
  rw [ofHSHom_multiplier _ g, ofHSHom_ket, eg] at eq
  exact eq.symm

end Wormholes.TracePairingData.CBU
