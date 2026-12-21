module

public import Wormholes.ThermalBound
public import Wormholes.UnitaryBordismCollars
public import Wormholes.SpatialLimit

/-!
# The thermal partition function from diagonal matrix elements

Take M = |C_B(1/2)⟩_Bord. Gluing a cylinder with parameter β > 0
to B ⊔ B̄ adds β at each end. Thus ζ(M† ∘ C_{B ⊔ B̄}(β) ∘ M)
is ζ(S¹_{1+2β} × B) by (B.26). A right limit at zero gives an
upper bound on the real part on an interval. With the scalar axioms,
the value at t > 0 is ‖ |C_B(t/2)⟩ ‖² by (3.22) and (3.32),
hence real and nonnegative. This calculation requires no topology
on the set of closed bordisms.
-/

@[expose] public noncomputable section

namespace Wormholes

open Set Filter
open scoped Topology

namespace Bordisms.Cylinders

universe u v r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  {bordisms : Bordisms.{u,v,r} Closed Obj} (cylinders : bordisms.Cylinders)

/-- Gluing C_{A ⊔ Ā}(t) to |C_A(s)⟩_Bord gives |C_A(t+s+t)⟩_Bord. -/
theorem act_ketBordism (J : bordisms.Conjugation cylinders) (A : Obj) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    bordisms.comp (cylinders.cyl (bordisms.disj A (bordisms.bar A)) t) (bordisms.ketBordism A A
      (cylinders.cyl A s)) =
      bordisms.ketBordism A A (cylinders.cyl A (t+s+t)) := by
  have h := J.natural (cylinders.atTime A t ht) (cylinders.atTime A t ht) (cylinders.atTime A s hs)
  rw [J.cylinder, cylinders.reflect, ← cylinders.union, ← cylinders.append, ← cylinders.append] at h
  rwa [cylinders.cyl_pos _ _ ht, cylinders.cyl_pos _ _ hs, cylinders.cyl_pos _ _ (add_pos (add_pos ht hs) ht)]

/-- For M = |C_A(s)⟩_Bord, the closed bordism M† ∘ C_{A ⊔ Ā}(t) ∘ M
is S¹_{2s+2t} × A, before evaluating ζ. -/
theorem ketBordism_overlap (J : bordisms.Conjugation cylinders) (A : Obj) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    let x := bordisms.ketBordism A A (cylinders.cyl A s)
    bordisms.reflection.overlap x (bordisms.comp (cylinders.cyl (bordisms.disj A (bordisms.bar A)) t) x) =
      bordisms.bordismTrace (cylinders.cyl A (2*s + 2*t)) := by
  dsimp only
  rw [cylinders.act_ketBordism J A s t hs ht]
  change bordisms.closed (bordisms.comp (bordisms.dag (bordisms.ketBordism A A (cylinders.cyl A s)))
    (bordisms.ketBordism A A (cylinders.cyl A (t+s+t)))) = _
  rw [bordisms.ketBordism_pairing, cylinders.cyl_pos _ _ hs, cylinders.reflect,
    cylinders.cyl_pos _ _ (add_pos (add_pos ht hs) ht), ← cylinders.append,
    ← cylinders.cyl_pos, show s+(t+s+t) = 2*s + 2*t by ring]

end Bordisms.Cylinders

namespace UnitaryBordism.Cylinders

open CategoryTheory Spatial Spatial.Germ.Outward
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData} (cylinders : unitaryBordisms.Cylinders)
    {ζ : unitaryBordisms.Closed → ℂ}

local notation "B" => unitaryBordisms.bordisms

/-- For each M : ∅ → A test the limit of ζ(M† ∘ C_A(t) ∘ M)
as t tends to zero from above. -/
def DiagonalLimit (ζ : unitaryBordisms.Closed → ℂ) : Prop :=
  ∀ A (f : (B).Hom (B).empty A),
    Tendsto (fun t => ζ ((B).reflection.overlap f ((B).comp (cylinders.cyl A t) f)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ζ ((B).reflection.overlap f f)))

/-- One diagonal matrix element for each B ⊔ B̄ suffices to bound
Re ζ(S¹_t × B) on a nonempty open interval in t > 0. This implication
uses no reflection positivity. -/
theorem thermalBound_of_diagonalLimit (h : cylinders.DiagonalLimit ζ) : cylinders.ThermalBound ζ := by
  intro A
  let x := (B).ketBordism A A (cylinders.cyl A (1/2))
  let a := (ζ ((B).reflection.overlap x x)).re
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (ζ ((B).reflection.overlap x ((B).comp (cylinders.cyl ((B).disj A ((B).bar A)) t) x))).re < a+1 :=
    (Complex.continuous_re.continuousAt.tendsto.comp (h _ x)).eventually
      (gt_mem_nhds (lt_add_one a))
  obtain ⟨δ,hδ,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hm
  change 0 < δ at hδ
  refine ⟨1,1+2*δ,a+1,one_pos,by linarith,?_⟩
  intro t ht
  obtain ⟨ht₁,ht₂⟩ := ht
  let s := (t-1)/2
  have hs : 0 < s := half_pos (sub_pos.mpr ht₁)
  have hx : (ζ ((B).reflection.overlap x ((B).comp (cylinders.cyl ((B).disj A ((B).bar A)) s) x))).re < a+1 :=
    hb (show s ∈ Ioo 0 δ from ⟨hs,by unfold s; linarith⟩)
  have e := cylinders.toCylinders.ketBordism_overlap (unitaryBordisms.bordismGluing.conjugation
    cylinders.toCylinders cylinders.stable)
    A (1/2) s (by norm_num) hs
  dsimp only at e
  rw [show 2*(1/2 : ℝ) + 2*s = t by unfold s; ring] at e
  rw [← e]
  exact hx.le

/-- Strong convergence on the universal preparation kets. -/
theorem ket_limit (hζ : unitaryBordisms.ScalarAxioms ζ) (h : cylinders.ThermalBound ζ)
    (A : Boundary.{w} Component) (f : (B).Hom (B).empty A) :
    Tendsto (fun t => (hζ.kernel A).ket ((B).comp (cylinders.cyl A t) f))
      (𝓝[>] (0 : ℝ)) (𝓝 ((hζ.kernel A).ket f)) := by
  obtain ⟨τ,hz,ht⟩ := cylinders.compatible_topology_iff_bound.mpr ⟨hζ,h⟩
  let := τ
  let P := (cylinders.diagrams ht).laws.toGluingIdentities.presentation.traceFolds
  have h₀ := (B).spatial.action_cylinder_strong hz.partition P (cylinders.collars ht)
    A ((hz.partition.kernel A).ket f)
  apply h₀.congr'
  filter_upwards with t
  exact (B).spatial.action_ket hz.partition P _ f

theorem thermalBound_iff_diagonalLimit (hζ : unitaryBordisms.ScalarAxioms ζ) :
    cylinders.ThermalBound ζ ↔ cylinders.DiagonalLimit ζ := by
  refine ⟨?_, cylinders.thermalBound_of_diagonalLimit⟩
  intro h A f
  have hn := (tendsto_const_nhds (x := (hζ.kernel A).ket f)).inner (𝕜 := ℂ)
    (cylinders.ket_limit hζ h A f)
  have hinner (g : (B).Hom (B).empty A) :
      inner ℂ ((hζ.kernel A).ket f) ((hζ.kernel A).ket g) = ζ ((B).reflection.overlap f g) :=
    (hζ.kernel A).inner_ket f g
  erw [← hinner f]
  exact hn.congr fun t => hinner ((B).comp (cylinders.cyl A t) f)

/-- The diagonal limit follows from composition, the formula
ζ(M) = ε(T(M)ω) for closed M and convergence on the states T(f)ω.
Here ω ∈ E(∅) and ε : E(∅) → ℂ are any vector and continuous
linear functional satisfying these hypotheses. A QFT uses
1 ∈ ℂ and the identification E(∅) ≃ ℂ in (4.9). -/
theorem diagonalLimit_of_evolution
    {E : Boundary.{w} Component → Type*} [∀ A, NormedAddCommGroup (E A)]
    [∀ A, NormedSpace ℂ (E A)]
    (T : ∀ {X Y}, (B).Hom X Y → E X →L[ℂ] E Y)
    (ω : E (B).empty) (ε : E (B).empty →L[ℂ] ℂ)
    (comp : ∀ {X Y Z} (g : (B).Hom Y Z) (f : (B).Hom X Y),
      T ((B).comp g f) = (T g).comp (T f))
    (scalar : ∀ f : (B).Hom (B).empty (B).empty, ε (T f ω) = ζ ((B).closed f))
    (lim : ∀ A (f : (B).Hom (B).empty A),
      Tendsto (fun t => T (cylinders.cyl A t) (T f ω)) (𝓝[>] (0 : ℝ)) (𝓝 (T f ω))) :
    cylinders.DiagonalLimit ζ := by
  intro A f
  have hn := (ε.comp (T ((B).dag f))).continuous.continuousAt.tendsto.comp (lim A f)
  change Tendsto (fun t => ζ ((B).closed ((B).comp ((B).dag f)
    ((B).comp (cylinders.cyl A t) f)))) _ (𝓝 (ζ ((B).closed ((B).comp ((B).dag f) f))))
  rw [← scalar, comp]
  apply hn.congr
  intro t
  rw [← scalar, comp, comp]
  rfl

/-- Positive-time continuity is equivalent to a short-collar limit on
individual preparations. The latter is automatic in any nondegenerate QFT. -/
theorem thermal_continuous_iff_diagonalLimit (hζ : unitaryBordisms.ScalarAxioms ζ) :
    (∀ A, ContinuousOn (fun t => ζ ((B).bordismTrace (cylinders.cyl A t))) (Ioi (0 : ℝ))) ↔
      cylinders.DiagonalLimit ζ :=
  (cylinders.thermal_continuous_iff_bound hζ).trans (cylinders.thermalBound_iff_diagonalLimit hζ)

end UnitaryBordism.Cylinders
end Wormholes
