import CubicalSignatureNativeFieldCubeLaws

namespace NatCubical.Glue.Sections.SignatureNativeFieldTraceExtension

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawType)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeFieldAnchors (Anchor Environment)
open SignatureMixedDependentChoices (OverMap split)

universe u

noncomputable section

/-- An additional local comparison is indexed by actual native fields and their chosen graphs.
    These rules can read earlier universe anchors. Their binder does not introduce a bare universe. -/
abbrev FieldRule :=
  ∀ {X Y : Context.{u}} {first next : Scope.{u}}
    {p : Map X first.total} {q : Map Y next.total} {change : Map X Y} {rank : Nat},
    Host.{u} → Host.{u} → (environment : Environment p q change rank) → (written : RawType) →
    ∀ {l : TypeForm first.total} {r : TypeForm next.total}, Graph l p → Graph r q → Type (u+2)

variable (rule : FieldRule.{u}) {X Y : Context.{u}} {first next : Scope.{u}} {sourceHost targetHost : Host.{u}}
  {p : Map X first.total} {q : Map Y next.total} {change : Map X Y} {rank : Nat}

inductive Step (environment : Environment p q change rank) (written : RawType)
    {l : TypeForm first.total} {r : TypeForm next.total} (source : Graph l p) (target : Graph r q) : Type (u+2) where
  | native (comparison : SignatureNativeFieldCubes.Step (sourceHost := sourceHost) (targetHost := targetHost)
      environment written source target)
  | additional (comparison : rule sourceHost targetHost environment written source target)

namespace Step

variable {rule} {environment : Environment p q change rank} {written : RawType}
  {l : TypeForm first.total} {r : TypeForm next.total} {source : Graph l p} {target : Graph r q}
  (step : Step rule (sourceHost := sourceHost) (targetHost := targetHost) environment written source target)

def introduced :
    Option (Anchor (first := first.bind l) (next := next.bind r) source.lift target.lift change rank 0) := by
  cases step with
  | native comparison => exact comparison.introduced
  | additional _ => exact none

def nextEnvironment : Environment (first := first.bind l) (next := next.bind r) source.lift target.lift change rank :=
  environment.extend source target step.introduced

end Step

set_option genSizeOf false in
/-- The actual native telescope and model projections drive both the original rules and the
    adjoining rules, so one trace can use either kind at each checked field position. -/
inductive Trace : ∀ {first next : Scope.{u}} {written : RawSignature}
    (sourceFields : Fields sourceHost first written) (targetFields : Fields targetHost next written)
    {p : Map X first.total} {q : Map Y next.total},
    OverMap (basePrefix sourceFields) p → OverMap (basePrefix targetFields) q →
    Environment p q change rank → Type (u+2) where
  | empty {first next : Scope.{u}} {p : Map X first.total} {q : Map Y next.total}
      (source : OverMap (Map.identityMap first.total) p) (target : OverMap (Map.identityMap next.total) q)
      (environment : Environment p q change rank) :
      Trace (.empty first) (.empty next) source target environment
  | extend {first next : Scope.{u}} {written : RawType} {rest : RawSignature}
      {l : TypeForm first.total} {r : TypeForm next.total}
      {sourceRead : RawType.Derives sourceHost first written l} {targetRead : RawType.Derives targetHost next written r}
      {sourceFields : Fields sourceHost (first.bind l) rest} {targetFields : Fields targetHost (next.bind r) rest}
      {p : Map X first.total} {q : Map Y next.total}
      {source : OverMap (basePrefix (.extend l sourceRead sourceFields)) p}
      {target : OverMap (basePrefix (.extend r targetRead targetFields)) q} {environment : Environment p q change rank}
      (morphism : Step rule (sourceHost := sourceHost) (targetHost := targetHost) environment written
        (split (basePrefix sourceFields) source).1 (split (basePrefix targetFields) target).1)
      (tail : Trace sourceFields targetFields (split (basePrefix sourceFields) source).2
        (split (basePrefix targetFields) target).2 morphism.nextEnvironment) :
      Trace (.extend l sourceRead sourceFields) (.extend r targetRead targetFields) source target environment

abbrev Reader (sourceHost targetHost : Host.{u}) (change : Map X Y) (rank : Nat) :=
  ∀ {first next : Scope.{u}} {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total},
    RawType.Derives sourceHost first written l → RawType.Derives targetHost next written r →
    ∀ {p : Map X first.total} {q : Map Y next.total}
      (environment : Environment p q change rank) (source : Graph l p) (target : Graph r q),
      Option (Step rule (sourceHost := sourceHost) (targetHost := targetHost) environment written source target)

variable {rule} (reader : Reader rule sourceHost targetHost change rank)

def compile :
    ∀ {first next : Scope.{u}} {written : RawSignature}
      (sourceFields : Fields sourceHost first written) (targetFields : Fields targetHost next written)
      {p : Map X first.total} {q : Map Y next.total}
      (source : OverMap (basePrefix sourceFields) p) (target : OverMap (basePrefix targetFields) q)
      (environment : Environment p q change rank), Option (Trace rule sourceFields targetFields source target environment)
  | _, _, _, .empty _, .empty _, _, _, source, target, environment => some (.empty source target environment)
  | _, _, _, .extend _ leftRead sourceFields, .extend _ rightRead targetFields, _, _, source, target, environment =>
      let left := split (basePrefix sourceFields) source
      let right := split (basePrefix targetFields) target
      (reader leftRead rightRead environment left.1 right.1).bind fun selected =>
        (compile sourceFields targetFields left.2 right.2 selected.nextEnvironment).map (.extend selected)
termination_by structural _ _ _ sourceFields _ _ _ _ _ _ => sourceFields

namespace Trace

variable {written : RawSignature} {sourceFields : Fields sourceHost first written}
  {targetFields : Fields targetHost next written} {source : OverMap (basePrefix sourceFields) p}
  {target : OverMap (basePrefix targetFields) q} {environment : Environment p q change rank}

def ofNative (rule : FieldRule.{u}) (trace : SignatureNativeFieldCubes.Trace sourceFields targetFields source target environment) :
    Trace rule sourceFields targetFields source target environment := by
  induction trace with
  | empty source target current => exact .empty source target current
  | extend head tail induction => exact .extend (.native head) induction

variable (trace : Trace rule sourceFields targetFields source target environment)

theorem checks (_trace : Trace rule sourceFields targetFields source target environment) :
    SignatureKaposiKovacsSyntax.checkSignature sourceHost first written = some sourceFields.finish ∧
      SignatureKaposiKovacsSyntax.checkSignature targetHost next written = some targetFields.finish :=
  ⟨sourceFields.checks, targetFields.checks⟩

def follows (reader : Reader rule sourceHost targetHost change rank) : Prop := by
  induction trace with
  | empty => exact True
  | @extend first next written rest l r leftRead rightRead leftFields rightFields p q source target environment head tail induction =>
    exact reader leftRead rightRead environment (split (basePrefix leftFields) source).1 (split (basePrefix rightFields) target).1 =
      some head ∧ induction

theorem replays (reader : Reader rule sourceHost targetHost change rank) (found : trace.follows reader) :
    compile reader sourceFields targetFields source target environment = some trace := by
  induction trace with
  | empty => rfl
  | @extend first next written rest l r leftRead rightRead leftFields rightFields p q source target environment head tail induction =>
    let left := split (basePrefix leftFields) source
    let right := split (basePrefix rightFields) target
    have selected : reader leftRead rightRead environment left.1 right.1 = some head := found.1
    exact (congrArg (fun choice => choice.bind fun slot =>
      (compile reader leftFields rightFields left.2 right.2 slot.nextEnvironment).map (Trace.extend slot)) selected).trans
        (congrArg (Option.map (Trace.extend head)) (induction found.2))

def finalEnvironment :
    ∀ {first next : Scope.{u}} {written : RawSignature}
      {sourceFields : Fields sourceHost first written} {targetFields : Fields targetHost next written}
      {p : Map X first.total} {q : Map Y next.total}
      {source : OverMap (basePrefix sourceFields) p} {target : OverMap (basePrefix targetFields) q}
      {environment : Environment p q change rank},
    Trace rule sourceFields targetFields source target environment →
      Environment (first := sourceFields.finish) (next := targetFields.finish) source.val target.val change rank
  | first, next, _, _, _, p, q, _, _, _, .empty source target environment =>
    let left : source.val = p := source.property
    let right : target.val = q := target.property
    cast (congrArg (fun name => Environment (first := first) (next := next) name target.val change rank) left.symm)
      (cast (congrArg (fun name => Environment (first := first) (next := next) p name change rank) right.symm) environment)
  | _, _, _, _, _, _, _, _, _, _, .extend (sourceFields := left) (targetFields := right) _ tail =>
    @finalEnvironment _ _ _ left right _ _ _ _ _ tail

theorem finalEnvironment_ofNative (rule : FieldRule.{u})
    (before : SignatureNativeFieldCubes.Trace sourceFields targetFields source target environment) :
    (ofNative rule before).finalEnvironment = before.finalEnvironment := by
  induction before with
  | empty => rfl
  | extend head tail induction => exact induction

end Trace

end
end NatCubical.Glue.Sections.SignatureNativeFieldTraceExtension
