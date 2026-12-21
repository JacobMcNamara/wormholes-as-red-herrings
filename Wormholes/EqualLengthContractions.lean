module

public import Wormholes.CollarContraction

/-!
# Reduction of the contraction identities to cylinders

For equal cylinder parameters on the two copies of each factor, the
contraction reduces to the cylinder of parameter 2s + 4t. Assuming this
identity, we first allow arbitrary bordisms on the factor outside the
ket bordism. Factoring off short cylinders then proves the identity for
arbitrary bordisms on all factors.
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

namespace CollarContraction
variable (D₀ : CollarContraction boundaryOps A X Y T)

def Contracts (f g : bordisms.Hom A A) (b c d e : bordisms.Hom X X) : Prop :=
  D₀.contract (D₀.insert f b c) (D₀.insert g d e) =
    bordisms.comp (bordisms.dag (bordisms.comp b c))
      (bordisms.comp (bordisms.comp (D₀.outerBordism g) (bordisms.dag (D₀.outerBordism f))) (bordisms.comp d e))

/-- The contraction with two copies of |C_A(s)⟩_Bord and four copies of
C_X(t) gives C_X(2s + 4t). -/
def CylinderIdentity : Prop :=
  ∀ s t, 0 < s → 0 < t →
    D₀.contract (D₀.insert (cylinders.cyl A s) (cylinders.cyl X t) (cylinders.cyl X t))
      (D₀.insert (cylinders.cyl A s) (cylinders.cyl X t) (cylinders.cyl X t)) =
        cylinders.cyl X ((t+t) + ((s+s) + (t+t)))

theorem contracts_cylinders (h : D₀.CylinderIdentity) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    D₀.Contracts (cylinders.cyl A s) (cylinders.cyl A s) (cylinders.cyl X t) (cylinders.cyl X t)
      (cylinders.cyl X t) (cylinders.cyl X t) := by
  rw [Contracts, h s t hs ht, D₀.cyl s hs, cylinders.self _ _ hs, ← cylinders.add _ _ _ ht ht,
    cylinders.self _ _ (add_pos ht ht), ← cylinders.add _ _ _ hs hs,
    ← cylinders.add _ _ _ (add_pos hs hs) (add_pos ht ht),
    ← cylinders.add _ _ _ (add_pos ht ht) (add_pos (add_pos hs hs) (add_pos ht ht))]

theorem insert_cut (f : bordisms.Hom A A) (b c d e : bordisms.Hom X X) :
    D₀.insert f (bordisms.comp (bordisms.comp b c) d) e = bordisms.comp (D₀.insert f b c)
      (bordisms.comp d e) := by
  rw [bordisms.assoc, D₀.slide, bordisms.assoc, D₀.last]

omit [CommMonoid Closed] in
theorem cylinder_cut (cylinders : bordisms.CylinderSemigroup) {X : Obj} (b d : bordisms.Hom X X) :
    ∃ t : ℝ, 0 < t ∧ ∃ u v : bordisms.Hom X X,
      b = bordisms.comp (bordisms.comp (cylinders.cyl X t) (cylinders.cyl X t)) u ∧
      d = bordisms.comp (bordisms.comp (cylinders.cyl X t) (cylinders.cyl X t)) v := by
  obtain ⟨r,hr,x,hx⟩ := cylinders.cut b
  obtain ⟨s,hs,y,hy⟩ := cylinders.cut d
  let t := min r s / 4
  have ht : 0 < t := div_pos (lt_min hr hs) (by norm_num)
  have h₁ : 0 < r - (t+t) := by
    have h : 4 * t ≤ r := by dsimp [t]; linarith [min_le_left r s]
    linarith
  have h₂ : 0 < s - (t+t) := by
    have h : 4 * t ≤ s := by dsimp [t]; linarith [min_le_right r s]
    linarith
  refine ⟨t,ht,bordisms.comp (cylinders.cyl X (r-(t+t))) x,bordisms.comp (cylinders.cyl X (s-(t+t))) y,?_,?_⟩
  · rw [← cylinders.add X t t ht ht, ← bordisms.assoc, ← cylinders.add _ _ _ (add_pos ht ht) h₁,
      add_sub_cancel, hx]
  · rw [← cylinders.add X t t ht ht, ← bordisms.assoc, ← cylinders.add _ _ _ (add_pos ht ht) h₂,
      add_sub_cancel, hy]

/-- Keep the two copies of |C_A(s)⟩_Bord and allow arbitrary b,c,d,e on X. -/
theorem contracts_cylinder_pair (boundaryGeometry : boundaryOps.BoundaryGeometry) (h : D₀.CylinderIdentity)
    (s : ℝ) (hs : 0 < s)
    (b c d e : bordisms.Hom X X) : D₀.Contracts (cylinders.cyl A s) (cylinders.cyl A s) b c d e := by
  obtain ⟨t,ht,u,v,rfl,rfl⟩ := cylinder_cut cylinders b d
  have he := D₀.contracts_cylinders h s t hs ht
  unfold Contracts contract at he ⊢
  rw [D₀.insert_cut, D₀.insert_cut, bordisms.reverse, ← boundaryGeometry.action.post_comp]
  simp only [bordisms.assoc] at he ⊢
  rw [← bordisms.assoc (bordisms.dag (D₀.insert _ _ _)), he]
  simp only [bordisms.assoc, bordisms.reverse]

/-- The cylinder identity implies the contraction identity for all bordisms. -/
theorem of_cylinderIdentity (boundaryGeometry : boundaryOps.BoundaryGeometry) (h : D₀.CylinderIdentity)
    (f g : bordisms.Hom A A) (b c d e : bordisms.Hom X X) : D₀.Contracts f g b c d e := by
  obtain ⟨s,hs,hf⟩ := D₀.split f
  obtain ⟨t,ht,hg⟩ := D₀.split g
  let r := min s t / 2
  have hr : 0 < r := half_pos (lt_min hs ht)
  obtain ⟨a,ha,hf'⟩ := hf r hr ((half_lt_self (lt_min hs ht)).trans_le (min_le_left _ _))
  obtain ⟨z,hz,hg'⟩ := hg r hr ((half_lt_self (lt_min hs ht)).trans_le (min_le_right _ _))
  obtain ⟨u,_,b',rfl⟩ := cylinders.cut b
  obtain ⟨v,_,d',rfl⟩ := cylinders.cut d
  let k := r + (r+r)
  have hk : 0 < k := add_pos hr (add_pos hr hr)
  have h₀ := D₀.contracts_cylinder_pair boundaryGeometry h k hk (bordisms.comp (bordisms.comp (bordisms.dag z)
    (cylinders.cyl X u)) b') c
    (bordisms.comp (bordisms.comp (bordisms.dag a) (cylinders.cyl X v)) d') e
  rw [Contracts, D₀.cyl k hk] at h₀
  rw [Contracts, hf', hg', D₀.transfer, ← D₀.extend r hr, ← D₀.extend r hr, h₀, ha, hz]
  simp only [k, bordisms.reverse, bordisms.invol, bordisms.assoc]

end CollarContraction
end BoundaryOps
end Wormholes.TracePairingData
