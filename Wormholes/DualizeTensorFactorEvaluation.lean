module

public import Wormholes.DualizeTensorFactor
public import Wormholes.MorphismRange
public import Wormholes.MixedPowerFirstFactor

/-!
# Moving a letter commutes with the mixed matrix evaluation
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)
  (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))


variable (T : ∀ p, sectors.Resolution (symmetricLaws.mixedPower sectors i p))

set_option maxHeartbeats 1000000 in
theorem dualizeTensorFactor_eval (a b n m : ℕ)
    (f : symmetricLaws.mixedPower sectors i (b,m) ⟶ symmetricLaws.mixedPower sectors i (a,n+1)) :
    mixedPowerTranspose (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) a b n m
      ((symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).eval cylinders
        (symmetricLaws.integralSectorDimensions sectors) T
        (a,n+1) (b,m) f) =
      (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).eval cylinders
        (symmetricLaws.integralSectorDimensions sectors) T
        (a,n) (b+1,m) (symmetricLaws.dualizeTensorFactor sectors unitorLaws i a b n m f) := by
  let L := symmetricLaws.powerFamilyDiagrams sectors twistLaws i
  let S₀ := symmetricLaws.powerResolution sectors i
  have hs := symmetricLaws.powerFamily_moveFirstFactor sectors unitorLaws twistLaws i
    (symmetricLaws.headCoherence_of_hexagon unitorLaws tri hp hh) hi b n
  have hm := L.eval_post cylinders (symmetricLaws.integralSectorDimensions sectors) S₀ _ (L.dagger _ hs)
    (symmetricLaws.positiveOfMixed sectors unitorLaws i b a (n+1) m f)
  change (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).eval cylinders
    (symmetricLaws.integralSectorDimensions sectors) S₀ (n+(b+1)) (m+a)
    (symmetricLaws.positiveOfMixed sectors unitorLaws i b a (n+1) m f ≫ imageDagger partitionFunction
      traceFolds (symmetricLaws.moveFirstFactor sectors unitorLaws i b n)) =
    (firstFactorSwap (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) b n)ᴴ *
      L.eval cylinders (symmetricLaws.integralSectorDimensions sectors) S₀ (n+1+b) (m+a)
        (symmetricLaws.positiveOfMixed sectors unitorLaws i b a (n+1) m f) at hm
  ext ⟨x,q⟩ ⟨y,r⟩
  obtain ⟨⟨k,r⟩,rfl⟩ := (Fin.consEquiv (n := b) (fun _ => Fin (sectors.d cylinders i))).surjective r
  rw [Fin.consEquiv_apply, mixedPowerTranspose_apply, symmetricLaws.mixedPowerDiagrams_entry sectors unitorLaws
    twistLaws i tri hi hc hp hh S₀,
    symmetricLaws.mixedPowerDiagrams_entry sectors unitorLaws twistLaws i tri hi hc hp hh S₀,
      symmetricLaws.positiveOfMixed_dualizeTensorFactor,
    symmetricLaws.moveFirstFactorIso_inv, hm]
  exact (mixedPower_firstFactor_entry _ (symmetricLaws.sign_sq twistLaws sectors i)
    (sectors.d cylinders i) a b n _ x r k _).symm


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
