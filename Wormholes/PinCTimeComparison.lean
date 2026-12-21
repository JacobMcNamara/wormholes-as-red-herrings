module

public import Wormholes.PinCTimeRecognition
public import Wormholes.PinCTwist

/-!
# The geometric comparisons with a connection

The three arrows are characterized on the original open strip. The
candidate twist is tested separately by its action on the zero slice
and the projected rotation path.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Tube

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}

variable (c : Tube V VectorSpace cover b)

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))


variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (c.slice.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (c.slice.map (frame V)))


open CategoryTheory Wormholes.Spatial.Germ


variable [FiniteDimensional ℝ DetLine]
local notation "collar" => c.collar base hb unitVector hd hL unitDet unitNormal
local notation "orientedCover" => PinCCollar.orientedCover (collar)

theorem time_doubleRho (h : c.Symmetric)
    (f : OrientedCoverWithNormal.Hermitian (orientedCover)) (g : OrientedCoverWithNormal.Hermitian (orientedCover).conjugate.reversed)
    (hf : c.HasReflectionLift base hb unitVector unitDet unitNormal f.germ.top)
    (hg : c.HasReflectionLift base hb unitVector unitDet.opposite unitNormal.opposite g.germ.top) :
    OrientedCoverWithNormal.comparison f g = (orientedCover).doubleConjugation := by
  have h₁ := (c.recognize_first base hb unitVector hd hL unitDet unitNormal h f).mp hf
  have h₂ := (c.recognize_both base hb unitVector hd hL unitDet unitNormal h g).mp hg
  subst f g
  exact doubleRho_eq_doubleConjugation c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL unitDet
    unitNormal

theorem time_inverseDualCompRho (h : c.Symmetric)
    (f : OrientedCoverWithNormal.Hermitian (orientedCover)) (g : OrientedCoverWithNormal.Hermitian (orientedCover).conjugate)
    (z : (orientedCover) ⟶ (orientedCover))
    (hf : c.HasReflectionLift base hb unitVector unitDet unitNormal f.germ.top)
    (hg : c.HasReflectionLift base hb unitVector unitDet.opposite unitNormal g.germ.top)
    (hz : IsFrameRotation c.slice c.isOpen base hb c.sliceContinuous unitVector unitDet unitNormal z) :
    OrientedCoverWithNormal.comparison f ((OrientedCoverWithNormal.reverseArrowOfTime V).map g) = z ≫
      (orientedCover).doubleConjugation := by
  have h₁ := (c.recognize_first base hb unitVector hd hL unitDet unitNormal h f).mp hf
  have h₂ := (c.recognize_conjugate base hb unitVector hd hL unitDet unitNormal h g).mp hg
  have h₃ := interchange_of_frameRotation c.slice c.isOpen base hb c.sliceContinuous unitVector unitDet
    unitNormal z hz
  subst f g z
  exact inverseDualCompRho_eq_twist c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL unitDet
    unitNormal

theorem time_ratio (h : c.Symmetric)
    (f : OrientedCoverWithNormal.Hermitian (orientedCover)) (g : OrientedCoverWithNormal.Hermitian (orientedCover).conjugate)
    (k : OrientedCoverWithNormal.Hermitian (orientedCover).conjugate.reversed) (z : (orientedCover) ⟶ (orientedCover))
    (hf : c.HasReflectionLift base hb unitVector unitDet unitNormal f.germ.top)
    (hg : c.HasReflectionLift base hb unitVector unitDet.opposite unitNormal g.germ.top)
    (hk : c.HasReflectionLift base hb unitVector unitDet.opposite unitNormal.opposite k.germ.top)
    (hz : IsFrameRotation c.slice c.isOpen base hb c.sliceContinuous unitVector unitDet unitNormal z) :
    OrientedCoverWithNormal.comparison f ((OrientedCoverWithNormal.reverseArrowOfTime V).map g) = z ≫
      OrientedCoverWithNormal.comparison f k :=
  (c.time_inverseDualCompRho base hb unitVector hd hL unitDet unitNormal h f g z hf hg hz).trans
    (congrArg (fun u => z ≫ u) (c.time_doubleRho base hb unitVector hd hL unitDet unitNormal h f k hf hk).symm)

end Wormholes.PinPlus.PinC.Tube
