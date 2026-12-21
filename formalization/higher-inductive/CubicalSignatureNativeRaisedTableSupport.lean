import CubicalSignatureNativeRecursiveKanTower
import CubicalSignatureNativePrefixGuardedRawTableRule
import CubicalSignatureNativeRelativeKanSmallness

namespace NatCubical.Glue.Sections.SignatureNativeRaisedTableSupport

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised raisedMap)
open SignatureNativePrefixTableContinuity (Probe Relation)
open SignatureNativeRawAritySmallSupport (Embeds)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeIndexedSupportedCompletion (SupportedRule)
open SignatureNativePrefixGuardedRawTableRule (rawSignature)
open SignatureNativeGuardedCellFilling (faceContext inclusion pullFace)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature first)
open SignatureNativeRecursiveKanTower (theory free chosenKan outgoing)
open SignatureNativeOrdinalStageInitiality (Under category)
open SignatureCocycleNerveInitiality (InitialAt)

universe u

noncomputable section

def raiseObject {A : Context.{u}} (old : Object A) : Object (raised A) :=
  ⟨raised old.total, raisedMap old.project⟩

def raiseMove {A : Context.{u}} {X Y : Object A} (old : Move X Y) : Move (raiseObject X) (raiseObject Y) :=
  ⟨raisedMap old.val, Map.equal_of_apply_eq fun point =>
    congrArg ULift.up (congrArg (fun name => name.apply point.down) old.property)⟩

section Probes

variable {Q K : Context.{u}} (q : Map Q K) {d : Nat} (base : (raised K).At d)

def readProbe (probe : Probe (raisedMap q) base) : Probe q base.down :=
  ⟨probe.degree, probe.sub, probe.slot.down, congrArg ULift.down probe.over⟩

def raiseProbe (probe : Probe q base.down) : Probe (raisedMap q) base :=
  ⟨probe.degree, probe.sub, ⟨probe.slot⟩, congrArg ULift.up probe.over⟩

theorem raise_read_probe (probe : Probe (raisedMap q) base) : raiseProbe q base (readProbe q base probe) = probe := rfl

theorem read_raise_probe (probe : Probe q base.down) : readProbe q base (raiseProbe q base probe) = probe := rfl

def readRelation : Relation (raisedMap q) base → Relation q base.down
  | .restrict probe move => .restrict (readProbe q base probe) move
  | .congruent probe move same => .congruent (readProbe q base probe) move same

def raiseRelation : Relation q base.down → Relation (raisedMap q) base
  | .restrict probe move => .restrict (raiseProbe q base probe) move
  | .congruent probe move same => .congruent (raiseProbe q base probe) move same

theorem raise_read_relation (relation : Relation (raisedMap q) base) :
    raiseRelation q base (readRelation q base relation) = relation := by cases relation <;> rfl

theorem read_raise_relation (relation : Relation q base.down) :
    readRelation q base (raiseRelation q base relation) = relation := by cases relation <;> rfl

/-- One universe higher, the support can name all original parameters,
their original generalized arguments and all original relations. -/
abbrev Support := Σ rank : Nat, Σ param : K.At rank, Probe q param ⊕ Relation q param

theorem probes_in_support : Embeds (Probe (raisedMap q) base) (Support q) := by
  refine ⟨fun probe => ⟨d, base.down, .inl (readProbe q base probe)⟩, ?_⟩
  intro first next same
  have points := Sum.inl.inj (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj same).2)).2)
  exact congrArg (raiseProbe q base) points

theorem relations_in_support : Embeds (Relation (raisedMap q) base) (Support q) := by
  refine ⟨fun relation => ⟨d, base.down, .inr (readRelation q base relation)⟩, ?_⟩
  intro first next same
  have equations := Sum.inr.inj (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj same).2)).2)
  exact ((raise_read_relation q base first).symm.trans (congrArg (raiseRelation q base) equations)).trans
    (raise_read_relation q base next)

end Probes

/-- The original explicit guarded recursive-table rule, including its
selected argument on the actual written face. -/
structure WrittenTable where
  K : Context.{u}
  Q : Context.{u}
  projection : Map Q K
  face : CofibrantParameterFace Cofibrations.original K
  select : Map (faceContext face) Q
  selects : select.thenMap projection = inclusion face

namespace WrittenTable

variable (source : WrittenTable.{u})

abbrev original (A : Context.{u}) : Signature A := rawSignature source.projection source.face source.select source.selects

def originalGenerated (A : Context.{u}) : Generated (source.original A).input :=
  .tabulate source.projection SignatureNativePrefixGuardedRawTableRule.slots (.parameter .carrier _)

def down {S : Context.{u}} : Map (raised S) S := ⟨ULift.down, fun _ _ => rfl⟩

abbrev raisedFace := pullFace source.face down

def raisedSelect : Map (faceContext source.raisedFace) (raised source.Q) where
  apply point := ⟨source.select.apply ⟨point.val.down, point.property⟩⟩
  natural point sub := congrArg ULift.up (source.select.natural ⟨point.val.down, point.property⟩ sub)

theorem raised_selects : source.raisedSelect.thenMap (raisedMap source.projection) = inclusion source.raisedFace :=
  Map.equal_of_apply_eq fun point => congrArg ULift.up
    (congrArg (fun name => name.apply ⟨point.val.down, point.property⟩) source.selects)

/-- Only the representation universe changes; each upper table uses
the original parameter, slot map, face and selected argument. -/
abbrev promoted (A : Context.{u}) : Signature (raised A) :=
  rawSignature (raisedMap source.projection) source.raisedFace source.raisedSelect source.raised_selects

def generated (A : Context.{u}) : Generated (source.promoted A).input :=
  .tabulate (raisedMap source.projection) SignatureNativePrefixGuardedRawTableRule.slots (.parameter .carrier _)

/-- No old-size support hypothesis is needed. The same support also
serves the actual written guarded part of the promoted rule. -/
def supported (A : Context.{u}) : SupportedRule (Support source.projection) (source.promoted A) where
  input := source.generated A
  guard := .restrict (source.generated A) _ source.raisedFace
  inputSupport := ⟨fun parameter => ⟨probes_in_support source.projection parameter,
    relations_in_support source.projection parameter⟩, True.intro⟩
  guardSupport := ⟨fun parameter => ⟨probes_in_support source.projection parameter,
    relations_in_support source.projection parameter⟩, True.intro⟩

end WrittenTable

end
end NatCubical.Glue.Sections.SignatureNativeRaisedTableSupport
