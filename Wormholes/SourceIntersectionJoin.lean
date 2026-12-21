module

public import Wormholes.SourceIntersectionData
public import Wormholes.SourcePathHalves

import all TauCeti.Topology.Homotopy.HomotopyPullback.Basic

/-!
# The comparison path of a matching family

The path from the first restriction to the second goes backwards
along the first arm and forwards along the second.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Coherent

open CategoryTheory Opposite
open scoped unitInterval


universe u v w b
variable {C : Type u} [Category.{v} C] {S : C}

variable {F : Diagram.{u,v,w} Cᵒᵖ} {J : GrothendieckTopology C}
  {O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
  {p : O ⟶ X false} {q : O ⟶ X true}

variable (sq : IsPullback p q (f false) (f true))

namespace Span

open Node


open TauCeti
abbrev Intersection (F : Diagram.{u,v,w} Cᵒᵖ) (p : O ⟶ X false) (q : O ⟶ X true) :=
  HomotopyPullback (F.map p.op) (F.map q.op)

variable {sq}

def piece (i : Bool) : C(Data.{u,v,w,b} F sq,F.obj (op (X i))) :=
  ⟨fun x => x.sectionAt (side i),Matching.continuous_section (F := F) (P := patches.{u,v,b} sq) (side i)⟩

def middle : C(Data.{u,v,w,b} F sq,F.obj (op O)) :=
  ⟨fun x => x.sectionAt both,Matching.continuous_section (F := F) (P := patches.{u,v,b} sq) both⟩

def armMap (i : Bool) :
    (middle.{u,v,w,b} (F := F) (sq := sq)).Homotopy
      ((F.map (edge p q i).op).comp (piece i)) where
  toFun z := (path z.2 i).toContinuousMap z.1
  continuous_toFun := (path_continuous i).comp continuous_swap
  map_zero_left x := (path x i).source
  map_one_left x := (path x i).target

def join : C(Data.{u,v,w,b} F sq,Intersection F p q) :=
  HomotopyPullback.lift (piece false) (piece true)
    ((armMap false).symm.trans (armMap true))

theorem join_path (x : Data.{u,v,w,b} F sq) (t : I) :
    (join x).val.2.2 t = ((path x false).symm.trans (path x true)) t := by
  change (((armMap false).symm.trans (armMap true)).evalAt x) t = _
  erw [PathDescent.eval_trans]
  rfl

theorem join_injective : Function.Injective (join.{u,v,w,b} (F := F) (sq := sq)) := by
  intro x y h
  have e (t : I) :
      ((path x false).symm.trans (path x true)) t =
        ((path y false).symm.trans (path y true)) t := by
    erw [← join_path x t,← join_path y t]
    exact congrArg (fun z : Intersection F p q => z.val.2.2 t) h
  have he (i : Bool) (t : I) :
      (path x i).toContinuousMap t = (path y i).toContinuousMap t := by
    cases i
    · exact (Halves.recover_left (path x false) (path x true) t).symm.trans
        ((e (Halves.left t)).trans (Halves.recover_left (path y false) (path y true) t))
    · exact (Halves.recover_right (path x false) (path x true) t).symm.trans
        ((e (Halves.right t)).trans (Halves.recover_right (path y false) (path y true) t))
  apply Matching.ext
  intro i r
  induction i, r using cases_flag sq with
  | v i =>
    cases i with
    | side j =>
      cases j
      · exact congrArg (fun z : Intersection F p q => z.val.1) h
      · exact congrArg (fun z : Intersection F p q => z.val.2.1) h
    | both => exact ((path x false).source.symm.trans (he false 0)).trans (path y false).source
  | e j t => exact he j t

end Span
end Wormholes.Source.Coherent
