module

public import Wormholes.BUQFTTensor
public import Wormholes.FrontNaturality
public import WStar.TensorNormal

/-!
# Boundary action of a category-valued theory

An outgoing relabeling determines the incoming action by the dagger.
Nondegeneracy implies that the induced unitaries respect identities
and composition. Separate normality gives the product law, without
assuming an identity bordism at any nonempty boundary.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Wormholes.TracePairingData.BordismDaggerFunctor.TensorProductData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction :
    PartitionFunction reflection}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [MonoidalCategory C] {𝒵 : BordismDaggerFunctor bordisms C}
  (T : 𝒵.TensorProductData boundaryOps partitionFunction) {A B X Y : Obj}

theorem pre (u : boundaryOps.Iso A B) (f : bordisms.Hom A X) :
    𝒵.map (boundaryOps.pre u f) = TauCeti.dagger (T.iso u) ≫ 𝒵.map f := by
  rw [BoundaryOps.pre, 𝒵.adjoint, T.post, 𝒵.adjoint, dagger_comp, dagger_dagger]

variable [∀ X Y : C, Norm (X ⟶ Y)] {targetStructure : WStar.Presentation C}
  (n : 𝒵.Nondegenerate targetStructure cylinders) (postLaws : boundaryOps.PostLaws)

include n postLaws

theorem iso_ident (A : Obj) : T.iso (boundaryOps.ident A) = 𝟙 (𝒵.obj A) := by
  apply targetStructure.ext_of_approx (n A)
  intro t
  rw [← T.post, postLaws.ident, Category.comp_id]

theorem iso_comp (u : boundaryOps.Iso B X) (v : boundaryOps.Iso A B) :
    T.iso (boundaryOps.comp u v) = T.iso v ≫ T.iso u := by
  apply targetStructure.ext_of_approx (n A)
  intro t
  rw [← T.post, postLaws.comp, T.post, T.post, Category.assoc]

theorem iso_pair (t : targetStructure.TensorNormal) (u : boundaryOps.Iso A B) (v : boundaryOps.Iso X Y) :
    (T.iso u ⊗ₘ T.iso v) ≫ (T.tensorator B Y).hom = (T.tensorator A X).hom ≫ T.iso (boundaryOps.pair u v) := by
  have hx := (t.right (𝒵.obj X) _ _).tendsto (n A)
  have hy := (t.left (𝒵.obj A) _ _).tendsto (n X)
  rw [CategoryTheory.Functor.map_id] at hx hy
  apply targetStructure.ext_of_approx hx
  intro r
  apply targetStructure.ext_of_approx hy
  intro s
  change 𝒵.obj A ◁ 𝒵.map (cylinders.cyl X s) ≫ 𝒵.map (cylinders.cyl A r) ▷ 𝒵.obj X ≫ _ =
    𝒵.obj A ◁ 𝒵.map (cylinders.cyl X s) ≫ 𝒵.map (cylinders.cyl A r) ▷ 𝒵.obj X ≫ _
  rw [← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc, ← T.post, ← T.post, T.natural,
    ← postLaws.pair, T.post, ← tensorHom_def'_assoc, reassoc_of% T.natural]

end Wormholes.TracePairingData.BordismDaggerFunctor.TensorProductData
