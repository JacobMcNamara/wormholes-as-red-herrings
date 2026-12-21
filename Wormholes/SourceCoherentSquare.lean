module

public import Wormholes.SourceCoherentDiagram

/-!
# The two routes around a coherence square

A square gives a homotopy relative to both endpoints, even when the
endpoints of the given paths are only propositionally identified.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Coherent

open CategoryTheory Opposite
open scoped unitInterval


variable {Y : Type*} [TopologicalSpace Y] {a b c d a' d' : Y}

theorem square (squareMap : C(I × I, Y)) (p : Path a b) (q : Path b d) (r : Path a' c) (s : Path c d')
    (hp : ∀ t, squareMap (0,t) = p t) (hq : ∀ t, squareMap (t,1) = q t)
    (hr : ∀ t, squareMap (t,0) = r t) (hs : ∀ t, squareMap (1,t) = s t)
    (ha : a = a') (hd : d = d') : (p.trans q).Homotopic ((r.trans s).cast ha hd) := by
  let f : C(I,Y) := ⟨fun t => squareMap (0,t),squareMap.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let g : C(I,Y) := ⟨fun t => squareMap (1,t),squareMap.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let m : f.Homotopy g := ⟨squareMap,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨k⟩ := Path.Homotopic.map_trans_evalAt m Path.id
  have e : a = f 0 := ((hp 0).trans p.source).symm
  have l : d = g 1 := ((hq 1).trans q.target).symm
  refine ⟨(k.pathCast e l).cast ?_ ?_⟩
  · ext t
    simp only [Path.cast_coe,Path.trans_apply]
    split_ifs
    · exact hp _
    · exact hq _
  · ext t
    simp only [Path.cast_coe,Path.trans_apply]
    split_ifs
    · exact hr _
    · exact hs _

theorem constant_paths (p q : Path a d) (r : Y) (hp : ∀ s, p s = r) (hq : ∀ s, q s = r) :
    p.Homotopic q := by
  have e : p = q := by ext t; exact (hp t).trans (hq t).symm
  exact e ▸ Path.Homotopic.refl p

end Wormholes.Source.Coherent
