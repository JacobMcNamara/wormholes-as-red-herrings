module

public import Wormholes.SpatialBoundaryComparison
public import Wormholes.SpatialBoundaryOps
public import Wormholes.GeometricAntiunitaryTest

/-!
# From spatial Hermitian structures to the dagger and ket

The connected components carry ρ_A and θ_A. Apply them componentwise
on a finite disjoint union. Reversing the arrow of time gives the
dual object and acts on isomorphisms by u ↦ (u^∨)⁻¹. The formulas
for N^∨, partial duality (3.10), the dagger (3.17) and the ket
(3.31) refer to the whole bordism. The last construction supplies
θ_A : A ⟶ Ā̄ from `twistAt`, using the equality A = Ā̄.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary.HermitianData

open Filter
open scoped Topology

open CategoryTheory TracePairingData
open Wormholes.Spatial

universe w u v c r a

variable {Component : Type u} [Groupoid.{v} Component]
  {Closed : Type c} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {bordisms : Bordisms.{c,_,r} Closed (Boundary.{w} Component)} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {J : Bordisms.Conjugation cylinders}
  (hermitianData : HermitianData Component) (he : bordisms.empty = empty Component) (hs : bordisms.disj = sum)
  (post : ∀ {X Y Z}, ComponentwiseIso Y Z → bordisms.Hom X Y → bordisms.Hom X Z)
  (δ : ∀ A, ComponentwiseIso A (bordisms.bar (bordisms.bar A)))


/-- Act by boundary isomorphisms and by the componentwise twist θ. -/
def ops (ht : cylinders.Thermal) (J : Bordisms.Conjugation cylinders) :
    BoundaryOps (cylinders.ketBordisms ht J) :=
  operations (cylinders.ketBordisms ht J) he hs post hermitianData.twistIso δ

/-- Reversing the arrow of time on a bordism and moving its
incoming boundary A to an outgoing A^∨. The last three equations
express compatibility with boundary identifications and duality. -/
structure PartialDuality (ht : cylinders.Thermal) (J : Bordisms.Conjugation cylinders) where
  reverse : ∀ {A D}, bordisms.Hom A D → bordisms.Hom (hermitianData.dual D) (hermitianData.dual A)
  dualizeInput : ∀ A D, bordisms.Hom A D ≃ bordisms.Hom bordisms.empty (bordisms.disj D (hermitianData.dual A))
  outgoing : ∀ {A D F} (v : ComponentwiseIso D F) (f : bordisms.Hom A D),
    dualizeInput A F (post v f) =
      post ((hermitianData.ops he hs post δ ht J).pair v (ident (hermitianData.dual A))) (dualizeInput A D f)
  incoming : ∀ {A D F} (u : ComponentwiseIso A F) (f : bordisms.Hom A D),
    dualizeInput F D ((hermitianData.ops he hs post δ ht J).pre u f) =
      post ((hermitianData.ops he hs post δ ht J).pair (ident D) (hermitianData.inverseDualIso u))
        (dualizeInput A D f)
  dualizeInput_reverse : ∀ {A D} (f : bordisms.Hom A D),
    dualizeInput (hermitianData.dual D) (hermitianData.dual A) (reverse f) =
      post ((hermitianData.ops he hs post δ ht J).pair (ident (hermitianData.dual A)) (hermitianData.eta D))
        (post ((hermitianData.ops he hs post δ ht J).swap D (hermitianData.dual A)) (dualizeInput A D f))

variable {hermitianData he hs post δ} (partialDuality : hermitianData.PartialDuality he hs post δ ht J)

def bordismDuality : Bordisms.BordismDuality (hermitianData.ops he hs post δ ht J) where
  dual := hermitianData.dual
  eta := hermitianData.eta
  inverseDualIso := hermitianData.inverseDualIso
  dualHom := partialDuality.reverse
  dualizeInput := partialDuality.dualizeInput
  dualizeInput_post := partialDuality.outgoing
  dualizeInput_pre := partialDuality.incoming
  dualizeInput_dual := partialDuality.dualizeInput_reverse

variable (e : bordisms.bar = (map hermitianData.bar).obj)
  (E : (hermitianData.ops he hs post δ ht J).BoundaryGeometry.{a})

/-- Equations (3.17) and (3.31) on bordisms. -/
structure Compatible : Prop where
  dagger : ∀ {A D} (f : bordisms.Hom A D),
    bordisms.dag f = post (E.action.inv (hermitianData.rhoAt e A)) ((hermitianData.ops he hs post δ ht J).pre
      (E.action.inv (hermitianData.rhoAt e D)) (partialDuality.reverse (J.conj f)))
  ket : ∀ {A D} (f : bordisms.Hom A D), bordisms.ketBordism A D f =
    post ((hermitianData.ops he hs post δ ht J).pair (ident D) (E.action.inv (hermitianData.eta
      (bordisms.bar A))))
      (partialDuality.dualizeInput (hermitianData.dual (bordisms.bar A)) D ((hermitianData.ops he hs post δ
        ht J).pre (hermitianData.rhoAt e A) f))

/-- Assemble the dagger, the ket and the Hermitian structures
of the spatial objects, using (ρ_{Ā}^∨)⁻¹ ∘ ρ_A = θ_A. -/
def hermitianStructure (g : Compatible partialDuality e E) : Bordisms.HermitianStructure E where
  toBordismDuality := bordismDuality partialDuality
  inverseDualCompRho := hermitianData.twistAt e
  rho := hermitianData.rhoAt e
  rho_dual := hermitianData.rhoAt_dual e
  dagger := g.dagger
  ket := g.ket

end Wormholes.Spatial.Boundary.HermitianData
