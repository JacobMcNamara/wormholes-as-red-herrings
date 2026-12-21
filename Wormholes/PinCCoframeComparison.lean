module

public import Wormholes.PinCCoframeRecognition
public import Wormholes.PinCTimeComparison

/-!
# The reflection and the twist in a time-dependent frame

The time normal and its opposite give the same underlying reflection
of the frame bundle, but the initial conditions for the lifts differ.
The endpoint of the lifted rotation of a frame gives an independent
test for the twist on the slice.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}

variable (coframes : TimeDependentCoframes V VectorSpace cover b)


variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))


open Submodule Tube
open scoped Manifold

variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine)
  (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V)))


open Wormholes.Spatial.Germ

open CategoryTheory
variable [FiniteDimensional ℝ DetLine]
local notation "orientedCover" => PinCCollar.orientedCover (coframes.fixed.collar base hb unitVector hd hL unitDet
  unitNormal)


theorem coframe_doubleRho (h : coframes.Symmetric) (hn : coframes.TimeNormal unitNormal)
    (f : OrientedCoverWithNormal.Hermitian (orientedCover)) (k : OrientedCoverWithNormal.Hermitian (orientedCover).conjugate.reversed)
    (hf : coframes.HasReflectionLift base hb unitVector unitDet unitNormal f.germ.top)
    (hk : coframes.HasReflectionLift base hb unitVector unitDet.opposite unitNormal.opposite k.germ.top) :
    OrientedCoverWithNormal.comparison f k = (orientedCover).doubleConjugation :=
  coframes.fixed.time_doubleRho base hb unitVector hd hL unitDet unitNormal h f k
    ((coframes.fixed_lift_iff base hb unitVector hd hL unitDet unitNormal h hn _).mp hf)
    ((coframes.fixed_lift_iff base hb unitVector hd hL unitDet.opposite unitNormal.opposite h
      (coframes.timeNormal_opposite unitNormal hn) _).mp hk)

theorem coframe_inverseDualCompRho (h : coframes.Symmetric) (hn : coframes.TimeNormal unitNormal)
    (f : OrientedCoverWithNormal.Hermitian (orientedCover)) (g : OrientedCoverWithNormal.Hermitian (orientedCover).conjugate)
    (z : (orientedCover) ⟶ (orientedCover))
    (hf : coframes.HasReflectionLift base hb unitVector unitDet unitNormal f.germ.top)
    (hg : coframes.HasReflectionLift base hb unitVector unitDet.opposite unitNormal g.germ.top)
    (hz : IsFrameRotation coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous
      unitVector unitDet unitNormal z) :
    OrientedCoverWithNormal.comparison f ((OrientedCoverWithNormal.reverseArrowOfTime V).map g) = z ≫
      (orientedCover).doubleConjugation :=
  coframes.fixed.time_inverseDualCompRho base hb unitVector hd hL unitDet unitNormal h f g z
    ((coframes.fixed_lift_iff base hb unitVector hd hL unitDet unitNormal h hn _).mp hf)
    ((coframes.fixed_lift_iff base hb unitVector hd hL unitDet.opposite unitNormal h hn _).mp hg) hz

theorem coframe_ratio (h : coframes.Symmetric) (hn : coframes.TimeNormal unitNormal)
    (f : OrientedCoverWithNormal.Hermitian (orientedCover)) (g : OrientedCoverWithNormal.Hermitian (orientedCover).conjugate)
    (k : OrientedCoverWithNormal.Hermitian (orientedCover).conjugate.reversed) (z : (orientedCover) ⟶ (orientedCover))
    (hf : coframes.HasReflectionLift base hb unitVector unitDet unitNormal f.germ.top)
    (hg : coframes.HasReflectionLift base hb unitVector unitDet.opposite unitNormal g.germ.top)
    (hk : coframes.HasReflectionLift base hb unitVector unitDet.opposite unitNormal.opposite k.germ.top)
    (hz : IsFrameRotation coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous
      unitVector unitDet unitNormal z) :
    OrientedCoverWithNormal.comparison f ((OrientedCoverWithNormal.reverseArrowOfTime V).map g) = z ≫
      OrientedCoverWithNormal.comparison f k := by
  rw [coframes.coframe_doubleRho base hb unitVector hd hL unitDet unitNormal h hn f k hf hk]
  exact coframes.coframe_inverseDualCompRho base hb unitVector hd hL unitDet unitNormal h hn f g z hf hg hz

end Wormholes.PinPlus.PinC.TimeDependentCoframes
