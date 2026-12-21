module

public import Wormholes.BUSums
public import WStar.Projection
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# The baby universe category 𝒞_BU (Definition 7.4)

We implement the W*-Cauchy completion (7.48) by taking direct sums
first and then images of projectors. Thus an object is im(P) for P
a projector on an orthogonal sum ⨁ᵢ Bᵢ. Between im(P) and im(Q)
we use exactly the equations Qf = f = fP of (7.46).
`ofSum` embeds a sum using its identity projector. The maps `splitι`
and `splitπ` below exhibit the image of any further projector in 𝒞_BU.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

namespace BUSum

variable {X Y : BUSum.{w} bordisms partitionFunction traceFolds}

@[simp] theorem dagger_zero (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    dagger (0 : X ⟶ Y) = 0 := by
  apply arrow_ext
  intro A x
  exact DFunLike.congr_fun (map_zero ContinuousLinearMap.adjoint) x

@[simp] theorem dagger_add (f g : X ⟶ Y) :
    dagger (f + g) = dagger f + dagger g := by
  apply arrow_ext
  intro A x
  exact DFunLike.congr_fun (map_add ContinuousLinearMap.adjoint (f.val A) (g.val A)) x

@[simp] theorem dagger_smul (c : ℂ) (f : X ⟶ Y) :
    dagger (c • f) = star c • dagger f := by
  apply arrow_ext
  intro A x
  exact DFunLike.congr_fun (ContinuousLinearMap.adjoint.map_smulₛₗ c (f.val A)) x

/-- The Hilbert-sum dagger is a conjugate-linear equivalence on hom spaces. -/
def daggerEquiv (X Y : BUSum.{w} bordisms partitionFunction traceFolds) : (X ⟶ Y) ≃ₗ⋆[ℂ] (Y ⟶ X) where
  toFun := dagger
  invFun := dagger
  left_inv := dagger_dagger
  right_inv := dagger_dagger
  map_add' := dagger_add
  map_smul' := dagger_smul

instance : TauCeti.DaggerCategory (BUSum.{w} bordisms partitionFunction traceFolds) where
  dagger := dagger
  dagger_id := dagger_id
  dagger_comp := dagger_comp
  dagger_dagger := dagger_dagger

instance : TauCeti.DaggerPreadditive (BUSum.{w} bordisms partitionFunction traceFolds) where
  dagger_add := dagger_add

instance : TauCeti.DaggerLinear ℂ (BUSum.{w} bordisms partitionFunction traceFolds) where
  dagger_smul := dagger_smul

end BUSum

/-- A categorical wavefunction X ∈ 𝒞_BU, presented as im(P) on the
sum `ambient`. Here `p` is P, with proofs of P² = P and P† = P. -/
structure CBU (bordisms : TracePairingData reflection) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) where
  ambient : BUSum.{w} bordisms partitionFunction traceFolds
  projector : ambient ⟶ ambient
  idempotent : projector ≫ projector = projector
  self : BUSum.dagger projector = projector

namespace CBU

variable {X Y V W : CBU.{w} bordisms partitionFunction traceFolds}

/-- The source and target support equations on an ambient bounded arrow. -/
def supportedSubmodule (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    Submodule ℂ (X.ambient ⟶ Y.ambient) :=
  WStar.corner ⟨X.ambient, X.projector, X.idempotent⟩ ⟨Y.ambient, Y.projector, Y.idempotent⟩

/-- Morphisms im(P) → im(Q) in the W*-Cauchy completion, as in (7.45). -/
abbrev Hom (X Y : CBU.{w} bordisms partitionFunction traceFolds) := supportedSubmodule X Y

instance : Category (CBU.{w} bordisms partitionFunction traceFolds) where
  Hom X Y := Hom X Y
  id X := ⟨X.projector, X.idempotent, X.idempotent⟩
  comp f g := ⟨f.val ≫ g.val, by rw [← Category.assoc, f.property.1],
    by rw [Category.assoc, g.property.2]⟩
  id_comp f := Subtype.ext f.property.1
  comp_id f := Subtype.ext f.property.2
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.val = g.val) : f = g := Subtype.ext h

@[simp] theorem id_val (X : CBU.{w} bordisms partitionFunction traceFolds) : (𝟙 X : Hom X X).val = X.projector := rfl

@[simp] theorem comp_val (f : X ⟶ Y) (g : Y ⟶ V) :
    (f ≫ g).val = f.val ≫ g.val := rfl

@[simp] theorem source_support (f : X ⟶ Y) : X.projector ≫ f.val = f.val := f.property.1

@[simp] theorem target_support (f : X ⟶ Y) : f.val ≫ Y.projector = f.val := f.property.2

instance : Preadditive (CBU.{w} bordisms partitionFunction traceFolds) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp X Y V f g k := by
    apply Subtype.ext
    exact Preadditive.add_comp _ _ _ f.val g.val k.val
  comp_add X Y V f g k := by
    apply Subtype.ext
    exact Preadditive.comp_add _ _ _ f.val g.val k.val

instance : Linear ℂ (CBU.{w} bordisms partitionFunction traceFolds) where
  homModule X Y := inferInstanceAs (Module ℂ (Hom X Y))
  smul_comp X Y V c f g := by
    apply Subtype.ext
    exact Linear.smul_comp _ _ _ c f.val g.val
  comp_smul X Y V f c g := by
    apply Subtype.ext
    exact Linear.comp_smul _ _ _ f.val c g.val

@[simp] theorem zero_val (X Y : CBU.{w} bordisms partitionFunction traceFolds) : (0 : X ⟶ Y).val = 0 := rfl

@[simp] theorem add_val (f g : X ⟶ Y) : (f + g).val = f.val + g.val := rfl

@[simp] theorem smul_val (c : ℂ) (f : X ⟶ Y) : (c • f).val = c • f.val := rfl

/-- Taking the ambient adjoint reverses the support equations. -/
def dagger (f : X ⟶ Y) : Y ⟶ X := by
  refine ⟨BUSum.dagger f.val, ?_, ?_⟩
  · have h := congrArg BUSum.dagger f.property.2
    simpa only [BUSum.dagger_comp, Y.self] using h
  · have h := congrArg BUSum.dagger f.property.1
    simpa only [BUSum.dagger_comp, X.self] using h

@[simp] theorem dagger_val (f : X ⟶ Y) : (dagger f).val = BUSum.dagger f.val := rfl

@[simp] theorem dagger_dagger (f : X ⟶ Y) : dagger (dagger f) = f :=
  Subtype.ext (BUSum.dagger_dagger f.val)

@[simp] theorem dagger_id (X : CBU.{w} bordisms partitionFunction traceFolds) : dagger (𝟙 X) = 𝟙 X :=
  Subtype.ext X.self

@[simp] theorem dagger_comp (f : X ⟶ Y) (g : Y ⟶ V) :
    dagger (f ≫ g) = dagger g ≫ dagger f :=
  Subtype.ext (BUSum.dagger_comp f.val g.val)

@[simp] theorem dagger_zero (X Y : CBU.{w} bordisms partitionFunction traceFolds) : dagger (0 : X ⟶ Y) = 0 :=
  Subtype.ext (BUSum.dagger_zero X.ambient Y.ambient)

@[simp] theorem dagger_add (f g : X ⟶ Y) : dagger (f + g) = dagger f + dagger g :=
  Subtype.ext (BUSum.dagger_add f.val g.val)

@[simp] theorem dagger_smul (c : ℂ) (f : X ⟶ Y) :
    dagger (c • f) = star c • dagger f :=
  Subtype.ext (BUSum.dagger_smul c f.val)

def daggerEquiv (X Y : CBU.{w} bordisms partitionFunction traceFolds) : (X ⟶ Y) ≃ₗ⋆[ℂ] (Y ⟶ X) where
  toFun := dagger
  invFun := dagger
  left_inv := dagger_dagger
  right_inv := dagger_dagger
  map_add' := dagger_add
  map_smul' := dagger_smul

instance : TauCeti.DaggerCategory (CBU.{w} bordisms partitionFunction traceFolds) where
  dagger := dagger
  dagger_id := dagger_id
  dagger_comp := dagger_comp
  dagger_dagger := dagger_dagger

instance : TauCeti.DaggerPreadditive (CBU.{w} bordisms partitionFunction traceFolds) where
  dagger_add := dagger_add

instance : TauCeti.DaggerLinear ℂ (CBU.{w} bordisms partitionFunction traceFolds) where
  dagger_smul := dagger_smul

/-- A Hilbert sum with its identity projection. -/
def ofSum (X : BUSum.{w} bordisms partitionFunction traceFolds) : CBU.{w} bordisms partitionFunction
    traceFolds where
  ambient := X
  projector := 𝟙 X
  idempotent := Category.id_comp _
  self := BUSum.dagger_id X

/-- The original Hilbert-sum category embeds with exactly its original arrows. -/
def inclusion : BUSum.{w} bordisms partitionFunction traceFolds ⥤ CBU.{w} bordisms partitionFunction
    traceFolds where
  obj := ofSum
  map f := ⟨f, Category.id_comp f, Category.comp_id f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance inclusion_faithful : (inclusion (bordisms := bordisms) (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)).Faithful where
  map_injective h := congrArg Subtype.val h

instance inclusion_full : (inclusion (bordisms := bordisms) (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)).Full where
  map_surjective f := ⟨f.val, rfl⟩

@[simp] theorem inclusion_dagger {X Y : BUSum.{w} bordisms partitionFunction traceFolds} (f : X ⟶ Y) :
    inclusion.map (BUSum.dagger f) = dagger (inclusion.map f) := rfl

instance : (inclusion (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds)).PreservesDagger where
  map_dagger := inclusion_dagger

/-- The projection object determined by a self-adjoint idempotent on any object. -/
def split (e : X ⟶ X) (he : e ≫ e = e) (hs : dagger e = e) : CBU.{w} bordisms partitionFunction traceFolds where
  ambient := X.ambient
  projector := e.val
  idempotent := congrArg (fun f : X ⟶ X => f.val) he
  self := congrArg (fun f : X ⟶ X => f.val) hs

/-- Inclusion of the new range into the original projection object. -/
def splitι (e : X ⟶ X) (he : e ≫ e = e) (hs : dagger e = e) : split e he hs ⟶ X :=
  ⟨e.val, (split e he hs).idempotent, e.property.2⟩

/-- Retraction onto the new range. -/
def splitπ (e : X ⟶ X) (he : e ≫ e = e) (hs : dagger e = e) : X ⟶ split e he hs :=
  ⟨e.val, e.property.1, (split e he hs).idempotent⟩

@[simp] theorem splitι_π (e : X ⟶ X) (he : e ≫ e = e) (hs : dagger e = e) :
    splitι e he hs ≫ splitπ e he hs = 𝟙 (split e he hs) :=
  Subtype.ext (split e he hs).idempotent

@[simp] theorem splitπ_ι (e : X ⟶ X) (he : e ≫ e = e) (hs : dagger e = e) :
    splitπ e he hs ≫ splitι e he hs = e :=
  Subtype.ext (split e he hs).idempotent

@[simp] theorem dagger_splitι (e : X ⟶ X) (he : e ≫ e = e) (hs : dagger e = e) :
    dagger (splitι e he hs) = splitπ e he hs :=
  Subtype.ext (split e he hs).self

/-- Every self-adjoint idempotent has a splitting with adjoint inclusion and retraction. -/
theorem splits (e : X ⟶ X) (he : e ≫ e = e) (hs : dagger e = e) :
    ∃ (Y : CBU.{w} bordisms partitionFunction traceFolds) (i : Y ⟶ X) (r : X ⟶ Y),
      i ≫ r = 𝟙 Y ∧ r ≫ i = e ∧ dagger i = r :=
  ⟨split e he hs, splitι e he hs, splitπ e he hs,
    splitι_π e he hs, splitπ_ι e he hs, dagger_splitι e he hs⟩

end CBU
end Wormholes.TracePairingData
