module

public import Wormholes.SmoothGlueBoundaryLifts
public import Wormholes.SmoothChangeRef
public import Wormholes.SmoothGlueReference
public import Wormholes.SmoothSewnCover
public import Wormholes.SmoothFits

/-!
# Existence of a marked gluing above a given identification
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable SignModel

namespace Space
universe u v w
variable {α : Type w} {X Y : Space.{u,v,w} α} {s : SignedEndpointPair α}

theorem step_over {N : Type u} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [Finite (ConnectedComponents N)] {C : Set N} {a b : X.boundary}
    (gluing : Glue X.boundary C a b) (k : Classified C) (c : ℤˣ)
    (hm : X.ends.pointData a = X.ends.pointData b)
    (ho : X.ends.input a = false) (hi : X.ends.input b = true) :
    ∃ (Y : Space.{u,v,w} α) (D : Step X Y), D.seam = ⟨X.names a,X.names b,c⟩ := by
  obtain ⟨u',F,hu,l,e⟩ := X.boundaryLifts.compatible X.cover a b gluing.ne
  let v' := gluing.reference k u' hu
  let s := l.lift a
  let t := frameRelabel X.cover (central c) (l.lift b)
  have he : F.axis s.val = F.axis t.val := l.axes_seam X.cover c hu hm ho hi
  let Y : Space.{u,v,w} α :=
    { base := N
      boundary := C
      finite := Finite.of_injective gluing.boundaryEmbedding gluing.boundaryEmbedding.injective
      shape := k
      ref := v'
      ends := gluing.kept X.ends
      total := gluing.Sewn X.cover s t
      π := gluing.sewProj X.cover s t
      cover := gluing.sewCover X.cover s t
      axes := gluing.sewAxes X.cover s t he
      boundaryLifts := gluing.glueBoundaryLifts X.cover s t he l v' fun _ => rfl
      names := gluing.boundaryEmbedding.trans X.names }
  exact ⟨Y,⟨a,b,c,gluing,gluing.makeLiftGlue X.cover X.boundaryLifts l e c hu hm ho hi v' (fun _ =>
    rfl),rfl⟩,rfl⟩

end Space

end Wormholes.SmoothOne
