import CubicalSignatureNativeFieldCubes

namespace NatCubical.Glue.Sections.SignatureNativeFieldCubes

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

variable {X Y : Context.{u}} {sourceHost targetHost : Host.{u}} {change : Map X Y} {rank : Nat}

set_option genSizeOf false in
/-- Compare the whole checked telescopes at the two specified native models in exterior rank.
The actual left and right graph restrictions determine the scope at every node. -/
inductive Trace :
    ∀ {first next : Scope.{u}} {written : RawSignature}
      (sourceFields : Fields sourceHost first written) (targetFields : Fields targetHost next written)
      {parameter : Map X first.total} {targetParameter : Map Y next.total},
      OverMap (basePrefix sourceFields) parameter → OverMap (basePrefix targetFields) targetParameter →
      Environment parameter targetParameter change rank → Type (u+2) where
  | empty {first next : Scope.{u}} {p : Map X first.total} {q : Map Y next.total}
      (source : OverMap (Map.identityMap first.total) p) (target : OverMap (Map.identityMap next.total) q)
      (environment : Environment p q change rank) :
      Trace (.empty first) (.empty next) source target environment
  | extend {first next : Scope.{u}} {written : RawType} {rest : RawSignature}
      {l : TypeForm first.total} {r : TypeForm next.total}
      {sourceRead : RawType.Derives sourceHost first written l}
      {targetRead : RawType.Derives targetHost next written r}
      {sourceFields : Fields sourceHost (first.bind l) rest} {targetFields : Fields targetHost (next.bind r) rest}
      {p : Map X first.total} {q : Map Y next.total}
      {source : OverMap (basePrefix (.extend l sourceRead sourceFields)) p}
      {target : OverMap (basePrefix (.extend r targetRead targetFields)) q}
      {environment : Environment p q change rank}
      (morphism : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written
        (split (basePrefix sourceFields) source).1 (split (basePrefix targetFields) target).1)
      (tail : Trace sourceFields targetFields
        (split (basePrefix sourceFields) source).2 (split (basePrefix targetFields) target).2 morphism.nextEnvironment) :
      Trace (.extend l sourceRead sourceFields) (.extend r targetRead targetFields) source target environment

/-- A cubical reader is run on both actual native derivations and their actual graph values. -/
abbrev Reader (sourceHost targetHost : Host.{u}) (change : Map X Y) (rank : Nat) :=
  ∀ {first next : Scope.{u}} {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total},
    RawType.Derives sourceHost first written l → RawType.Derives targetHost next written r →
    ∀ {p : Map X first.total} {q : Map Y next.total}
      (environment : Environment p q change rank) (source : Graph l p) (target : Graph r q),
      Option (Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target)

variable (reader : Reader sourceHost targetHost change rank)

def compile :
    ∀ {first next : Scope.{u}} {written : RawSignature}
      (sourceFields : Fields sourceHost first written) (targetFields : Fields targetHost next written)
      {p : Map X first.total} {q : Map Y next.total}
      (source : OverMap (basePrefix sourceFields) p) (target : OverMap (basePrefix targetFields) q)
      (environment : Environment p q change rank),
      Option (Trace sourceFields targetFields source target environment)
  | _, _, _, .empty _, .empty _, _, _, source, target, environment =>
      some (.empty source target environment)
  | _, _, _, .extend _ leftRead sourceFields, .extend _ rightRead targetFields, _, _, source, target, environment =>
      let left := split (basePrefix sourceFields) source
      let right := split (basePrefix targetFields) target
      (reader leftRead rightRead environment left.1 right.1).bind fun selected =>
        (compile sourceFields targetFields left.2 right.2 selected.nextEnvironment).map (.extend selected)
termination_by structural _ _ _ sourceFields _ _ _ _ _ _ => sourceFields

namespace Trace

variable {first next : Scope.{u}} {written : RawSignature}
  {sourceFields : Fields sourceHost first written} {targetFields : Fields targetHost next written}
  {parameter : Map X first.total} {targetParameter : Map Y next.total}
  {source : OverMap (basePrefix sourceFields) parameter} {target : OverMap (basePrefix targetFields) targetParameter}
  {environment : Environment parameter targetParameter change rank}
  (checked : Trace sourceFields targetFields source target environment)

theorem checks (_checked : Trace sourceFields targetFields source target environment) :
    SignatureKaposiKovacsSyntax.checkSignature sourceHost first written = some sourceFields.finish ∧
      SignatureKaposiKovacsSyntax.checkSignature targetHost next written = some targetFields.finish :=
  ⟨sourceFields.checks, targetFields.checks⟩

/-- A trace follows a reader when that reader selects its actual morphism at every declaration. -/
def follows (reader : Reader sourceHost targetHost change rank) : Prop := by
  induction checked with
  | empty => exact True
  | @extend first next written rest l r sourceRead targetRead sourceFields targetFields p q source target environment head tail induction =>
    exact reader sourceRead targetRead environment (split (basePrefix sourceFields) source).1 (split (basePrefix targetFields) target).1 =
      some head ∧ induction

theorem replays (reader : Reader sourceHost targetHost change rank) (found : checked.follows reader) :
    compile reader sourceFields targetFields source target environment = some checked := by
  induction checked with
  | empty => rfl
  | @extend first next written rest l r leftRead rightRead leftFields rightFields p q source target environment head tail induction =>
    let left := split (basePrefix leftFields) source
    let right := split (basePrefix rightFields) target
    have selected : reader leftRead rightRead environment left.1 right.1 = some head := found.1
    exact (congrArg (fun choice => choice.bind fun slot =>
      (compile reader leftFields rightFields left.2 right.2 slot.nextEnvironment).map (Trace.extend slot)) selected).trans
        (congrArg (Option.map (Trace.extend head)) (induction found.2))

/-- Restrict every universe-map cube and every whole transport square at once. The
    environment equality identifies the actual next scope after each restriction. -/
def restrict {degree : Nat} (sub : CubeSub rank degree) :
    Trace sourceFields targetFields source target (environment.restrict sub) := by
  induction checked with
  | empty first next current => exact .empty first next (current.restrict sub)
  | extend morphism tail induction =>
    exact .extend (morphism.restrict sub) ((morphism.nextEnvironment_restrict sub).symm ▸ induction)

def finalEnvironment :
    ∀ {first next : Scope.{u}} {written : RawSignature}
      {sourceFields : Fields sourceHost first written} {targetFields : Fields targetHost next written}
      {p : Map X first.total} {q : Map Y next.total}
      {source : OverMap (basePrefix sourceFields) p} {target : OverMap (basePrefix targetFields) q}
      {environment : Environment p q change rank},
    Trace sourceFields targetFields source target environment →
      Environment (first := sourceFields.finish) (next := targetFields.finish) source.val target.val change rank
  | first, next, _, _, _, p, q, _, _, _, .empty source target environment =>
    let left : source.val = p := source.property
    let right : target.val = q := target.property
    cast (congrArg (fun name => Environment (first := first) (next := next) name target.val change rank) left.symm)
      (cast (congrArg (fun name => Environment (first := first) (next := next) p name change rank) right.symm) environment)
  | _, _, _, _, _, _, _, _, _, _, .extend (sourceFields := left) (targetFields := right) _ tail =>
    @finalEnvironment _ _ _ left right _ _ _ _ _ tail

private theorem finalEnvironment_transport {updated : Environment parameter targetParameter change rank}
    (same : environment = updated) :
    (same ▸ checked : Trace sourceFields targetFields source target updated).finalEnvironment = checked.finalEnvironment := by
  cases same
  rfl

theorem finalEnvironment_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (checked.restrict sub).finalEnvironment = checked.finalEnvironment.restrict sub := by
  induction checked with
  | empty source target current =>
    rcases source with ⟨original, sourceEq⟩
    rcases target with ⟨destination, targetEq⟩
    change original = _ at sourceEq
    change destination = _ at targetEq
    cases sourceEq
    cases targetEq
    rfl
  | extend morphism tail induction =>
    exact (finalEnvironment_transport (tail.restrict sub) (morphism.nextEnvironment_restrict sub).symm).trans induction

private theorem retag_at {L R : Scope.{u}} {p pp : Map X L.total} {q qq : Map Y R.total}
    (left : p = pp) (right : q = qq) (entries : Environment p q change rank) {index : Nat}
    (anchor : Anchor p q change rank index) (located : entries index = some anchor) :
    let moved := cast (congrArg (fun name => Environment (first := L) (next := R) name qq change rank) left)
      (cast (congrArg (fun name => Environment (first := L) (next := R) p name change rank) right) entries)
    ∃ chosen, moved index = some chosen ∧ chosen.interpretation = anchor.interpretation := by
  cases left
  cases right
  exact ⟨anchor, located, rfl⟩

/-- A binder shifts the ordinary anchor index by one. The complete suffix leaves the
    original decoded cubes and their evaluated Russell codes exactly as supplied. -/
theorem retains {index : Nat} (anchor : Anchor parameter targetParameter change rank index)
    (found : environment index = some anchor) :
    ∃ chosen, checked.finalEnvironment (index + written.length) = some chosen ∧
      chosen.interpretation = anchor.interpretation := by
  induction checked generalizing index with
  | @empty first next p q source target environment =>
    have left : p = source.val := source.property.symm
    have right : q = target.val := target.property.symm
    simp only [finalEnvironment, List.length_nil, Nat.add_zero]
    exact retag_at left right environment anchor found
  | @extend first next written rest l r sourceRead targetRead sourceFields targetFields p q source target environment morphism tail induction =>
    let left := (split (basePrefix sourceFields) source).1
    let right := (split (basePrefix targetFields) target).1
    have moved : morphism.nextEnvironment (index+1) = some (anchor.weaken left right) :=
      Environment.extend_previous environment left right morphism.introduced anchor found
    have offset : index + 1 + rest.length = index + (written :: rest).length := by
      simp only [List.length_cons]
      omega
    have kept := induction (anchor.weaken left right) moved
    simp only [finalEnvironment]
    rw [← offset]
    exact kept

end Trace

end
end NatCubical.Glue.Sections.SignatureNativeFieldCubes
