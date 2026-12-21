module

public import Wormholes.ConjugateKetBoundary

/-!
# The ket bordism of a disjoint union

For f ∶ A → B and g ∶ C → V, the outgoing boundary of
|f⟩_Bord ⊔ |g⟩_Bord is (B ⊔ Ā) ⊔ (V ⊔ C̄). To get
|f ⊔ g⟩_Bord in (3.31), exchange the middle two factors and
identify Ā ⊔ C̄ with the conjugate of A ⊔ C. The only incoming
boundary identification is ∅ ⊔ ∅ ≅ ∅.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}

/-- The ordinary permutation `(A,B,C,D) ↦ (A,C,B,D)`, including its brackets. -/
def ketPermutation (boundaryOps : BoundaryOps kets) (A B C D : Obj) :
    boundaryOps.Iso (disjointUnion.obj (disjointUnion.obj A B) (disjointUnion.obj C D))
      (disjointUnion.obj (disjointUnion.obj A C) (disjointUnion.obj B D)) :=
  boundaryOps.comp (boundaryOps.reassoc A C (disjointUnion.obj B D))
    (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.assoc C B D))
      (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.pair (boundaryOps.swap B C)
        (boundaryOps.ident D)))
        (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.reassoc B C D))
          (boundaryOps.assoc A B (disjointUnion.obj C D)))))

namespace BoundaryGeometry.ConjugationLaws

variable {boundaryGeometry : boundaryOps.BoundaryGeometry}
  {conj : ∀ {A B}, bordisms.Hom A B → bordisms.Hom (kets.bar A) (kets.bar B)}
  (h : boundaryGeometry.ConjugationLaws conj)

/-- The boundary identification (B ⊔ Ā) ⊔ (V ⊔ C̄) ≅ (B ⊔ V) ⊔ overline(A ⊔ C). -/
def ketTensorIso (A B C V : Obj) :
    boundaryOps.Iso (disjointUnion.obj (disjointUnion.obj B (kets.bar A)) (disjointUnion.obj V (kets.bar C)))
      (disjointUnion.obj (disjointUnion.obj B V) (kets.bar (disjointUnion.obj A C))) :=
  boundaryOps.comp (boundaryOps.pair (boundaryOps.ident (disjointUnion.obj B V)) (h.conjugationTensorator A C))
    (boundaryOps.ketPermutation B (kets.bar A) V (kets.bar C))

/-- The isomorphisms for conjugation, compatibility with reassociation,
and naturality and compatibility of (3.31) with disjoint union.
The last identity uses ∅ ⊔ ∅ ≅ ∅ and requires no cylinder at t = 0. -/
structure KetLaws where
  iso : ∀ {A B}, boundaryOps.Iso A B → boundaryOps.Iso (kets.bar A) (kets.bar B)
  assoc : ∀ A B C,
    boundaryOps.comp (iso (boundaryOps.reassoc A B C))
      (boundaryOps.comp (h.conjugationTensorator A (disjointUnion.obj B C))
        (boundaryOps.pair (boundaryOps.ident (kets.bar A)) (h.conjugationTensorator B C))) =
    boundaryOps.comp (h.conjugationTensorator (disjointUnion.obj A B) C)
      (boundaryOps.comp (boundaryOps.pair (h.conjugationTensorator A B) (boundaryOps.ident (kets.bar C)))
        (boundaryOps.reassoc (kets.bar A) (kets.bar B) (kets.bar C)))
  post : ∀ {A B C} (u : boundaryOps.Iso B C) (f : bordisms.Hom A B),
    kets.ketBordism A C (boundaryOps.post u f) =
      boundaryOps.post (boundaryOps.pair u (boundaryOps.ident (kets.bar A))) (kets.ketBordism A B f)
  pre : ∀ {A B C} (u : boundaryOps.Iso A B) (f : bordisms.Hom A C),
    kets.ketBordism B C (boundaryOps.pre u f) =
      boundaryOps.post (boundaryOps.pair (boundaryOps.ident C) (iso u)) (kets.ketBordism A C f)
  pair : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.pre (boundaryOps.unitL spatial.empty) (kets.ketBordism (disjointUnion.obj A C)
      (disjointUnion.obj B V) (disjointUnion.pair f g)) =
      boundaryOps.post (h.ketTensorIso A B C V) (disjointUnion.pair (kets.ketBordism A B f)
        (kets.ketBordism C V g))

end BoundaryGeometry.ConjugationLaws
end Wormholes.TracePairingData.BoundaryOps
