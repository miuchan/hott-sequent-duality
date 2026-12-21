import CubicalSignatureNativePrefixUnderSeed
import CubicalSignatureNativeSmallAttachmentRelativeInitiality
import CubicalSignatureNativeAttachmentRoofCompletion

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentUnderSeed

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked)
open SignatureNativePrefixUnderSeed (under shape origin initial)
open SignatureNativeSmallAttachmentRelativeInitiality (Seeded Move)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem Pullback)
open RoofLocalization (Functor)
open RoofNerves
open SignatureCocycleNerveInitiality (Contraction)
open SignatureGraphRoofPostcomparison (render)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}
  (attached : Attachment arity) (seed : P.models.Obj)

/-- Use the same raw attachment at the underlying earlier model. -/
def attachment : Attachment (shape P seed arity) where
  total X := attached.total X.model
  project X := attached.project X.model
  map f := attached.map f.val
  map_id X := attached.map_id X.model
  map_comp f g := attached.map_comp f.val g.val

abbrev Actual := SignatureNativeSmallAttachmentRelativeInitiality.category attached seed
abbrev Routed := SignatureNativeSmallAttachmentModels.category (attachment attached seed)

private def put (X : Seeded attached seed) : Model (attachment attached seed) where
  display := ⟨⟨X.model.old, X.route⟩, X.model.family⟩
  name := X.model.name

private def read (X : Model (attachment attached seed)) : Seeded attached seed where
  model := ⟨⟨X.old.model, X.family⟩, X.name⟩
  route := X.old.route

/-- A named earlier route and the literal attachment model are retained. -/
def forward : Functor (Actual attached seed) (Routed attached seed) where
  obj := put attached seed
  map f := ⟨⟨⟨f.val.old, f.property⟩, f.val.display.value⟩, f.val.reads⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def backward : Functor (Routed attached seed) (Actual attached seed) where
  obj := read attached seed
  map f := ⟨⟨⟨f.old.val, f.display.value⟩, f.reads⟩, f.old.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem forward_backward : (forward attached seed).comp (backward attached seed) =
    Nerve.identity (Actual attached seed) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

theorem backward_forward : (backward attached seed).comp (forward attached seed) =
    Nerve.identity (Routed attached seed) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

theorem forward_mark {X Y : Seeded attached seed} (f : Move X Y) :
    Marked (attachment attached seed) ((forward attached seed).map f) ↔ Marked attached f.val := Iff.rfl

theorem backward_mark {X Y : Model (attachment attached seed)} (f : Arrow X Y) :
    Marked attached ((backward attached seed).map f).val ↔ Marked (attachment attached seed) f := Iff.rfl

private abbrev mark {X Y : Seeded attached seed} (f : Move X Y) := Marked attached f.val

private def readPullback {X Y Z : Seeded attached seed} (a : Move X Z) (b : Move Y Z)
    (pb : Pullback (D := Routed attached seed) ((forward attached seed).map a) ((forward attached seed).map b)) :
    Pullback (D := Actual attached seed) a b where
  apex := (backward attached seed).obj pb.apex
  left := (backward attached seed).map pb.left
  right := (backward attached seed).map pb.right
  square := congrArg (backward attached seed).map pb.square
  lift f g agrees := (backward attached seed).map
    (pb.lift ((forward attached seed).map f) ((forward attached seed).map g) (congrArg (forward attached seed).map agrees))
  lift_left f g agrees := congrArg (backward attached seed).map
    (pb.lift_left ((forward attached seed).map f) ((forward attached seed).map g) (congrArg (forward attached seed).map agrees))
  lift_right f g agrees := congrArg (backward attached seed).map
    (pb.lift_right ((forward attached seed).map f) ((forward attached seed).map g) (congrArg (forward attached seed).map agrees))
  unique f g agrees move onLeft onRight := congrArg (backward attached seed).map
    (pb.unique ((forward attached seed).map f) ((forward attached seed).map g) (congrArg (forward attached seed).map agrees)
      ((forward attached seed).map move) (congrArg (forward attached seed).map onLeft) (congrArg (forward attached seed).map onRight))

/-- Marked pullbacks in the actual comma preserve the original routes. -/
def hypercovers : HypercoverSystem (D := Actual attached seed) (mark attached seed) where
  identities X := (SignatureNativeSmallAttachmentHypercovers.hypercovers (attachment attached seed)).identities
    ((forward attached seed).obj X)
  composition first next := (SignatureNativeSmallAttachmentHypercovers.hypercovers (attachment attached seed)).composition
    (first := (forward attached seed).map _) (next := (forward attached seed).map _) first next
  isomorphisms inverse := (SignatureNativeSmallAttachmentHypercovers.hypercovers (attachment attached seed)).isomorphisms
    (inverse.elim fun i => ⟨GuardedCarrierReflection.mapInverse (forward attached seed) i⟩)
  baseChange a b covered :=
    let lifted := (SignatureNativeSmallAttachmentHypercovers.hypercovers (attachment attached seed)).baseChange
      ((forward attached seed).map a) ((forward attached seed).map b) covered
    ⟨readPullback attached seed a b lifted.val, lifted.property⟩

def forwardRoofs (X Y : Seeded attached seed) :=
  render (forward attached seed) (mark attached seed) (Marked (attachment attached seed))
    (fun f proof => (forward_mark attached seed f).2 proof) X Y

def backwardRoofs (X Y : Model (attachment attached seed)) :=
  render (backward attached seed) (Marked (attachment attached seed)) (mark attached seed)
    (fun f proof => (backward_mark attached seed f).1 proof) X Y

theorem forward_backward_roofs (X Y : Seeded attached seed) :
    (forwardRoofs attached seed X Y).comp
      (backwardRoofs attached seed ((forward attached seed).obj X) ((forward attached seed).obj Y)) =
      Nerve.identity (Cocycle.category (D := Actual attached seed) (mark attached seed) X Y) :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

private theorem routedBase (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))
    (X : (under P seed).models.Obj) : Small.{u} ((shape P seed arity).space X) := base X.model

private theorem routedSmall (small : Small.{u} (attached.total seed)) :
    Small.{u} ((attachment attached seed).total (origin P seed)) := small

variable (base : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (small : Small.{u} (attached.total seed))

/-- The relative free object becomes the same completed attachment at the
    identity route. The completion uses the original raw presheaf. -/
theorem free_reads :
    (forward attached seed).obj (SignatureNativeSmallAttachmentRelativeInitiality.free attached seed base small) =
      candidate (routedBase seed base) (routedSmall attached seed small) := rfl

/-- The actual relative free object's whole marked roof nerve contracts
    toward any target under the seed, keeping its specified earlier route. -/
def contract (Y : Seeded attached seed) :
    Contraction (Cocycle.category (D := Actual attached seed) (mark attached seed)
      (SignatureNativeSmallAttachmentRelativeInitiality.free attached seed base small) Y) := by
  let source := SignatureNativeSmallAttachmentRelativeInitiality.free attached seed base small
  let there := forwardRoofs attached seed source Y
  let back := backwardRoofs attached seed ((forward attached seed).obj source) ((forward attached seed).obj Y)
  have contraction : Contraction (Cocycle.category (D := Routed attached seed) (Marked (attachment attached seed))
      ((forward attached seed).obj source) ((forward attached seed).obj Y)) :=
    SignatureNativeAttachmentRoofCompletion.contractCandidate (routedBase seed base) (initial P seed)
      (routedSmall attached seed small) ((forward attached seed).obj Y)
  exact contraction.retractAlong there back ((forward_backward_roofs attached seed source Y).symm ▸ .refl _)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentUnderSeed
