module

public import Wormholes.BoundaryGeometry

/-!
# Contracting two bordisms after exchanging the outer factors

The two cases are (A ⊔ Ā) ⊔ A and Ā ⊔ (A ⊔ Ā). In both, the
isomorphism exchanging the outer factors lets us apply the adjoint
of a bordism on one factor by acting on the other. This reduces
the contraction identity to the case of cylinders.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
universe a u₀ v₀ w₀ r₀ h h'
variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u₀,v₀,w₀} Closed Obj} {bordisms : TracePairingData.{u₀,v₀,w₀,r₀} reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders}

namespace BoundaryOps
variable {boundaryOps : BoundaryOps kets} {A X Y T : Obj}

/-- Write T for the ordered disjoint union with outer factors X and
middle factor Y. In the first case X = A and `outerBordism` sends f to f.
In the second X = Ā and it sends f to the dagger of its conjugate.
`triple a b c` places a on the outer factor of the ket bordism, b in
the middle and c on the remaining factor. -/
structure CollarContraction (boundaryOps : BoundaryOps kets) (A X Y T : Obj) where
  exchangeOuter : boundaryOps.Iso T T
  triple : bordisms.Hom X X → bordisms.Hom Y Y → bordisms.Hom X X → bordisms.Hom T T
  insert : bordisms.Hom A A → bordisms.Hom X X → bordisms.Hom X X → bordisms.Hom X T
  outerBordism : bordisms.Hom A A → bordisms.Hom X X
  dag : ∀ a b c, bordisms.dag (triple a b c) = triple (bordisms.dag a) (bordisms.dag b) (bordisms.dag c)
  comp : ∀ a b c d e f, bordisms.comp (triple a b c) (triple d e f) =
    triple (bordisms.comp a d) (bordisms.comp b e) (bordisms.comp c f)
  exchangeOuter_natural : ∀ a b c (x : bordisms.Hom X T),
    boundaryOps.post exchangeOuter (bordisms.comp (triple a b c) x) = bordisms.comp (triple c b a)
      (boundaryOps.post exchangeOuter x)
  last : ∀ f b c d, bordisms.comp (insert f b c) d = insert f b (bordisms.comp c d)
  slide : ∀ f b c d, insert f (bordisms.comp b c) d = insert f b (bordisms.comp c d)
  cyl : ∀ s, 0 < s → outerBordism (cylinders.cyl A s) = cylinders.cyl X s
  extend : ∀ r, 0 < r → ∀ g b c,
    insert (cylinders.cyl A (r + (r + r))) (bordisms.comp g b) c =
      bordisms.comp (triple (cylinders.cyl X r) (cylinders.cyl Y r) g) (insert (cylinders.cyl A r) b c)
  split : ∀ f, ∃ t : ℝ, 0 < t ∧ ∀ r, 0 < r → r < t →
    ∃ F : bordisms.Hom X X,
      outerBordism f = bordisms.comp F (cylinders.cyl X (r + (r + r))) ∧
      ∀ g b c, insert f (bordisms.comp g b) c =
        bordisms.comp (triple (bordisms.comp F (cylinders.cyl X r)) (cylinders.cyl Y r) g)
          (insert (cylinders.cyl A r) b c)

namespace CollarContraction
variable (D₀ : CollarContraction boundaryOps A X Y T)

/-- Compose b with the prescribed exchange of outer factors (including
the twist on Ā) and then with a†. The result is a bordism X → X. -/
def contract (a b : bordisms.Hom X T) := bordisms.comp (bordisms.dag a) (boundaryOps.post D₀.exchangeOuter b)

theorem contract_triple (a c d f : bordisms.Hom X X) (b e : bordisms.Hom Y Y) (x y : bordisms.Hom X T) :
    D₀.contract (bordisms.comp (D₀.triple a b c) x) (bordisms.comp (D₀.triple d e f) y) =
    bordisms.comp (bordisms.dag x) (bordisms.comp
      (D₀.triple (bordisms.comp (bordisms.dag a) f) (bordisms.comp (bordisms.dag b) e)
        (bordisms.comp (bordisms.dag c) d))
      (boundaryOps.post D₀.exchangeOuter y)) := by
  rw [contract, bordisms.reverse, D₀.dag, D₀.exchangeOuter_natural, bordisms.assoc, ← D₀.comp, bordisms.assoc]

/-- Transfer the factors a and d to the opposite outer factors by taking
their daggers. This does not require an inverse to a cylinder. -/
theorem transfer (x y : bordisms.Hom X T) (a d z b c : bordisms.Hom X X) (v : bordisms.Hom Y Y) :
    D₀.contract (bordisms.comp (D₀.triple (bordisms.comp a z) v b) x) (bordisms.comp (D₀.triple
      (bordisms.comp d z) v c) y) =
    D₀.contract (bordisms.comp (D₀.triple z v (bordisms.comp (bordisms.dag d) b)) x)
      (bordisms.comp (D₀.triple z v (bordisms.comp (bordisms.dag a) c)) y) := by
  rw [D₀.contract_triple, D₀.contract_triple, bordisms.reverse, bordisms.reverse, bordisms.invol,
    bordisms.assoc, bordisms.assoc]

end CollarContraction

end BoundaryOps
end Wormholes.TracePairingData
