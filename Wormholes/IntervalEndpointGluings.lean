module

public import Wormholes.IntervalFlip

/-!
# A finite family of compatible gluing instructions
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

namespace IntervalGluingData

def run (p : IntervalGluingData α) (L : List (SignedEndpointPair α)) : IntervalGluingData α := L.foldl sew p

/-- Seams in a batch use distinct, active endpoints and different
seams have disjoint sets of endpoints. -/
structure Batch (p : IntervalGluingData α) (L : List (SignedEndpointPair α)) : Prop where
  valid : p.Valid
  active : ∀ s ∈ L, p.CanGlue s
  separated : L.Pairwise SignedEndpointPair.Sep

variable {p : IntervalGluingData α} {L M : List (SignedEndpointPair α)} {s t : SignedEndpointPair α}

@[simp] theorem run_nil (p : IntervalGluingData α) : p.run [] = p := rfl

@[simp] theorem run_cons (p : IntervalGluingData α) (s : SignedEndpointPair α) (L : List (SignedEndpointPair α)) :
    p.run (s :: L) = (p.sew s).run L := rfl

@[simp] theorem run_append (p : IntervalGluingData α) (L M : List (SignedEndpointPair α)) :
    p.run (L ++ M) = (p.run L).run M := List.foldl_append

theorem Batch.can (h : p.Batch (s :: L)) : p.CanGlue s :=
  h.active s List.mem_cons_self

theorem Batch.sep (h : p.Batch (s :: L)) (ht : t ∈ L) : s.Sep t :=
  (List.pairwise_cons.mp h.separated).1 t ht

theorem Batch.tail (h : p.Batch (s :: L)) : p.Batch L :=
  ⟨h.valid, fun i hi => h.active i (List.mem_cons_of_mem _ hi),
    (List.pairwise_cons.mp h.separated).2⟩

theorem Batch.perm (h : p.Batch L) (e : L.Perm M) : p.Batch M :=
  ⟨h.valid, fun t ht => h.active t (e.mem_iff.mpr ht),
    e.pairwise h.separated (fun d => d.symm)⟩

theorem Batch.nodup (h : p.Batch L) : L.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact h.separated.imp (fun {_ _} d he => d.1.1 (congrArg SignedEndpointPair.leftEndpoint he.symm))

theorem Batch.append_left (h : p.Batch (L ++ M)) : p.Batch L :=
  ⟨h.valid,fun t ht => h.active t (List.mem_append_left _ ht),
    (List.pairwise_append.mp h.separated).1⟩

theorem Batch.append_right (h : p.Batch (L ++ M)) : p.Batch M :=
  ⟨h.valid,fun t ht => h.active t (List.mem_append_right _ ht),
    (List.pairwise_append.mp h.separated).2.1⟩

/-- The finite gluing operator uses any enumeration of the prescribed set.
Independence of the enumeration requires the compatibility conditions. -/
def glue (p : IntervalGluingData α) (S : Finset (SignedEndpointPair α)) : IntervalGluingData α := p.run S.toList

def Ready (p : IntervalGluingData α) (S : Finset (SignedEndpointPair α)) : Prop := p.Batch S.toList

theorem ready_of (h : p.Valid) {S : Finset (SignedEndpointPair α)}
    (ha : ∀ s ∈ S, p.CanGlue s)
    (hd : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → s.Sep t) : p.Ready S :=
  ⟨h, fun s hs => ha s (Finset.mem_toList.mp hs),
    S.nodup_toList.pairwise_of_forall_ne (fun s hs t ht =>
      hd s (Finset.mem_toList.mp hs) t (Finset.mem_toList.mp ht))⟩

end IntervalGluingData

end Wormholes.PinPair
