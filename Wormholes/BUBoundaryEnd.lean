module

public import Wormholes.BUBoundaryBlocks
public import Wormholes.BUEndBlocks

/-!
# The star-algebra decomposition on the original boundary objects

The involution here is the original adjoint of the regular family. The
single-object embedding identifies that involution with the dagger of the
projected category. Its isometric star equivalence therefore computes
the blocks of the original double commutant itself.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X : CBUvN bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds) (cylinders : bordisms.CylinderSemigroup)

local instance boundaryEndSemiring (X : CBUvN bordisms partitionFunction traceFolds) :
    NonUnitalNonAssocSemiring (End X) :=
  (inferInstance : Ring (End X)).toNonUnitalNonAssocSemiring

local instance boundaryEndStar (X : CBUvN bordisms partitionFunction traceFolds) : StarRing (End X) where
  star f := End.of (vNDagger partitionFunction traceFolds f.asHom)
  star_involutive f := End.ext (vNDagger_invol partitionFunction traceFolds f.asHom)
  star_mul f g := End.ext (vNDagger_comp partitionFunction traceFolds g.asHom f.asHom)
  star_add f g := End.ext (vNDagger_add partitionFunction traceFolds f.asHom g.asHom)

attribute [local instance] boundaryHomGroup boundaryHomSpace

def boundaryEndEquiv (X : CBUvN bordisms partitionFunction traceFolds) :
    End X ≃⋆ₐ[ℂ] End (embedding.{w}.obj X) where
  toFun f := End.of (embedding.{w}.map f.asHom)
  invFun g := End.of (embedding.{w}.preimage g.asHom)
  left_inv f := End.ext (embedding.{w}.preimage_map f.asHom)
  right_inv g := End.ext (embedding.{w}.map_preimage g.asHom)
  map_add' f g := End.ext (map_add (boundaryHomEquiv.{w} X X) f.asHom g.asHom)
  map_smul' c f := End.ext (map_smul (boundaryHomEquiv.{w} X X) c f.asHom)
  map_mul' f g := End.ext (embedding.{w}.map_comp g.asHom f.asHom)
  map_star' f := End.ext (embedding_dagger.{w} f.asHom)

def composeStarEquiv {A B C : Type*} [Add A] [Mul A] [SMul ℂ A] [Star A]
    [CStarAlgebra B] [NonUnitalCStarAlgebra C] (e : A ≃⋆ₐ[ℂ] B) (d : B ≃⋆ₐ[ℂ] C) :=
  e.trans d

def boundaryEndBlocks (X : CBUvN bordisms partitionFunction traceFolds) :=
  composeStarEquiv (boundaryEndEquiv.{w} X) (endBlockEquiv sectors cylinders (embedding.{w}.obj X))

theorem boundaryEndBlocks_apply (f : End X) (i : sectors.Index) :
    (boundaryEndBlocks.{w} sectors cylinders X).toFun f i = boundaryBlockEquiv.{w} sectors cylinders X X
      f.asHom i := rfl

theorem boundaryEndBlocks_norm (f : End X) :
    ‖(boundaryEndBlocks.{w} sectors cylinders X).toFun f‖ = ‖BUSum.original f.asHom‖ :=
  boundaryBlockEquiv_norm.{w} sectors cylinders f.asHom

end Wormholes.TracePairingData.CBU
