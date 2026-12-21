import CubicalSignatureNativeFieldTraceExtension

namespace NatCubical.Glue.Sections.SignatureNativeFieldTraceExtension

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeFieldAnchors (Environment)
open SignatureMixedDependentChoices (OverMap split)

universe u

noncomputable section

variable (rule : FieldRule.{u})

abbrev Restriction :=
  ∀ {X Y : Context.{u}} {first next : Scope.{u}} {sourceHost targetHost : Host.{u}}
    {p : Map X first.total} {q : Map Y next.total} {change : Map X Y} {rank degree : Nat}
    {env : Environment p q change rank} {written : RawType}
    {l : TypeForm first.total} {r : TypeForm next.total} {source : Graph l p} {target : Graph r q},
    rule sourceHost targetHost env written source target → (sub : CubeSub rank degree) →
      rule sourceHost targetHost (env.restrict sub) written source target

structure Cubical where
  restrict : Restriction rule
  identity :
    ∀ {X Y : Context.{u}} {first next : Scope.{u}} {sourceHost targetHost : Host.{u}}
      {p : Map X first.total} {q : Map Y next.total} {change : Map X Y} {rank : Nat}
      {env : Environment p q change rank} {written : RawType}
      {l : TypeForm first.total} {r : TypeForm next.total} {source : Graph l p} {target : Graph r q}
      (value : rule sourceHost targetHost env written source target), HEq (restrict value CubeSub.identity) value
  compose :
    ∀ {X Y : Context.{u}} {first next : Scope.{u}} {sourceHost targetHost : Host.{u}}
      {p : Map X first.total} {q : Map Y next.total} {change : Map X Y} {rank d e : Nat}
      {env : Environment p q change rank} {written : RawType}
      {l : TypeForm first.total} {r : TypeForm next.total} {source : Graph l p} {target : Graph r q}
      (value : rule sourceHost targetHost env written source target) (one : CubeSub rank d) (two : CubeSub d e),
      HEq (restrict (restrict value one) two) (restrict value (one.thenDo two))
  congruent :
    ∀ {X Y : Context.{u}} {first next : Scope.{u}} {sourceHost targetHost : Host.{u}}
      {p : Map X first.total} {q : Map Y next.total} {change : Map X Y} {rank d : Nat}
      {env : Environment p q change rank} {written : RawType}
      {l : TypeForm first.total} {r : TypeForm next.total} {source : Graph l p} {target : Graph r q}
      (value : rule sourceHost targetHost env written source target) {one two : CubeSub rank d},
      CubeEquivalent one two → HEq (restrict value one) (restrict value two)

variable {rule} (laws : Cubical rule) {X Y : Context.{u}} {first next : Scope.{u}} {sourceHost targetHost : Host.{u}}
  {p : Map X first.total} {q : Map Y next.total} {change : Map X Y} {rank : Nat}

namespace Step

variable {env env' : Environment p q change rank} {written : RawType}
  {l : TypeForm first.total} {r : TypeForm next.total} {source : Graph l p} {target : Graph r q}

theorem native_congr
    {a : SignatureNativeFieldCubes.Step (sourceHost := sourceHost) (targetHost := targetHost) env written source target}
    {b : SignatureNativeFieldCubes.Step (sourceHost := sourceHost) (targetHost := targetHost) env' written source target}
    (same : env = env') (values : HEq a b) : HEq (Step.native (rule := rule) a) (Step.native (rule := rule) b) := by
  cases same
  cases values
  rfl

theorem additional_congr {a : rule sourceHost targetHost env written source target}
    {b : rule sourceHost targetHost env' written source target}
    (same : env = env') (values : HEq a b) :
    HEq (Step.additional (rule := rule) (sourceHost := sourceHost) (targetHost := targetHost) a)
      (Step.additional (rule := rule) (sourceHost := sourceHost) (targetHost := targetHost) b) := by
  cases same
  cases values
  rfl

variable (step : Step rule (sourceHost := sourceHost) (targetHost := targetHost) env written source target)

def restrict {degree : Nat} (sub : CubeSub rank degree) :
    Step rule (sourceHost := sourceHost) (targetHost := targetHost) (env.restrict sub) written source target :=
  match step with
  | .native value => .native (value.restrict sub)
  | .additional value => .additional (laws.restrict value sub)

theorem introduced_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (step.restrict laws sub).introduced = step.introduced.map (fun anchor => anchor.restrict sub) := by
  cases step with
  | native value => exact value.introduced_restrict sub
  | additional => rfl

theorem nextEnvironment_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (step.restrict laws sub).nextEnvironment = step.nextEnvironment.restrict sub := by
  unfold nextEnvironment
  rw [step.introduced_restrict laws sub, Environment.restrict_extend]

theorem restrict_id : HEq (step.restrict laws CubeSub.identity) step := by
  cases step with
  | native value => exact native_congr env.restrict_id value.restrict_id
  | additional value => exact additional_congr (rule := rule) env.restrict_id (laws.identity value)

theorem restrict_compose {d e : Nat} (one : CubeSub rank d) (two : CubeSub d e) :
    HEq ((step.restrict laws one).restrict laws two) (step.restrict laws (one.thenDo two)) := by
  cases step with
  | native value => exact native_congr (env.restrict_compose one two) (value.restrict_compose one two)
  | additional value => exact additional_congr (rule := rule) (env.restrict_compose one two) (laws.compose value one two)

theorem restrict_congruent {d : Nat} {one two : CubeSub rank d} (same : CubeEquivalent one two) :
    HEq (step.restrict laws one) (step.restrict laws two) := by
  cases step with
  | native value => exact native_congr (env.restrict_congruent same) (value.restrict_congruent same)
  | additional value => exact additional_congr (rule := rule) (env.restrict_congruent same) (laws.congruent value same)

end Step

namespace Trace

theorem empty_congr (source : OverMap (Map.identityMap first.total) p) (target : OverMap (Map.identityMap next.total) q)
    {env env' : Environment p q change rank} (same : env = env') :
    HEq (Trace.empty (rule := rule) (sourceHost := sourceHost) (targetHost := targetHost) source target env)
      (Trace.empty (rule := rule) (sourceHost := sourceHost) (targetHost := targetHost) source target env') := by
  cases same
  rfl

theorem extend_congr {written : RawType} {rest : RawSignature} {l : TypeForm first.total} {r : TypeForm next.total}
    {leftRead : RawType.Derives sourceHost first written l} {rightRead : RawType.Derives targetHost next written r}
    {leftFields : Fields sourceHost (first.bind l) rest} {rightFields : Fields targetHost (next.bind r) rest}
    {source : OverMap (basePrefix (.extend l leftRead leftFields)) p}
    {target : OverMap (basePrefix (.extend r rightRead rightFields)) q}
    {env env' : Environment p q change rank}
    {head : Step rule (sourceHost := sourceHost) (targetHost := targetHost) env written
      (split (basePrefix leftFields) source).1 (split (basePrefix rightFields) target).1}
    {head' : Step rule (sourceHost := sourceHost) (targetHost := targetHost) env' written
      (split (basePrefix leftFields) source).1 (split (basePrefix rightFields) target).1}
    {tail : Trace rule leftFields rightFields (split (basePrefix leftFields) source).2 (split (basePrefix rightFields) target).2
      head.nextEnvironment}
    {tail' : Trace rule leftFields rightFields (split (basePrefix leftFields) source).2 (split (basePrefix rightFields) target).2
      head'.nextEnvironment}
    (same : env = env') (heads : HEq head head') (tails : HEq tail tail') :
    HEq (Trace.extend head tail) (Trace.extend head' tail') := by
  cases same
  cases heads
  cases tails
  rfl

variable {written : RawSignature} {leftFields : Fields sourceHost first written} {rightFields : Fields targetHost next written}
  {source : OverMap (basePrefix leftFields) p} {target : OverMap (basePrefix rightFields) q} {env : Environment p q change rank}
  (trace : Trace rule leftFields rightFields source target env)

def restrict {degree : Nat} (sub : CubeSub rank degree) :
    Trace rule leftFields rightFields source target (env.restrict sub) := by
  induction trace with
  | empty source target current => exact .empty source target (current.restrict sub)
  | extend head tail induction =>
    exact .extend (head.restrict laws sub) ((head.nextEnvironment_restrict laws sub).symm ▸ induction)

theorem transport_heq {env' : Environment p q change rank} (same : env = env') :
    HEq (same ▸ trace : Trace rule leftFields rightFields source target env') trace := by
  cases same
  rfl

theorem restrict_transport_heq {env' : Environment p q change rank}
    (same : env = env') {degree : Nat} (sub : CubeSub rank degree) :
    HEq ((same ▸ trace : Trace rule leftFields rightFields source target env').restrict laws sub) (trace.restrict laws sub) := by
  cases same
  rfl

theorem restrict_id : HEq (trace.restrict laws CubeSub.identity) trace := by
  induction trace with
  | empty source target current => exact empty_congr source target current.restrict_id
  | extend head tail induction =>
    refine extend_congr (Environment.restrict_id _) (head.restrict_id laws) ?_
    exact (transport_heq (tail.restrict laws CubeSub.identity) (head.nextEnvironment_restrict laws CubeSub.identity).symm).trans induction

theorem restrict_compose {d e : Nat} (one : CubeSub rank d) (two : CubeSub d e) :
    HEq ((trace.restrict laws one).restrict laws two) (trace.restrict laws (one.thenDo two)) := by
  induction trace with
  | empty source target current => exact empty_congr source target (current.restrict_compose one two)
  | extend head tail induction =>
    let moved := (head.nextEnvironment_restrict laws one).symm ▸ tail.restrict laws one
    refine extend_congr (Environment.restrict_compose _ one two) (head.restrict_compose laws one two) ?_
    refine (transport_heq (moved.restrict laws two) ((head.restrict laws one).nextEnvironment_restrict laws two).symm).trans ?_
    refine (restrict_transport_heq laws (tail.restrict laws one) (head.nextEnvironment_restrict laws one).symm two).trans ?_
    exact induction.trans (transport_heq (tail.restrict laws (one.thenDo two))
      (head.nextEnvironment_restrict laws (one.thenDo two)).symm).symm

theorem restrict_congruent {d : Nat} {one two : CubeSub rank d} (same : CubeEquivalent one two) :
    HEq (trace.restrict laws one) (trace.restrict laws two) := by
  induction trace with
  | empty source target current => exact empty_congr source target (current.restrict_congruent same)
  | extend head tail induction =>
    refine extend_congr (Environment.restrict_congruent _ same) (head.restrict_congruent laws same) ?_
    exact (transport_heq (tail.restrict laws one) (head.nextEnvironment_restrict laws one).symm).trans
      (induction.trans (transport_heq (tail.restrict laws two) (head.nextEnvironment_restrict laws two).symm).symm)

theorem finalEnvironment_transport {env' : Environment p q change rank} (same : env = env') :
    (same ▸ trace : Trace rule leftFields rightFields source target env').finalEnvironment = trace.finalEnvironment := by
  cases same
  rfl

theorem finalEnvironment_restrict {degree : Nat} (sub : CubeSub rank degree) :
    (trace.restrict laws sub).finalEnvironment = trace.finalEnvironment.restrict sub := by
  induction trace with
  | empty source target current =>
    rcases source with ⟨original, sourceEq⟩
    rcases target with ⟨destination, targetEq⟩
    change original = _ at sourceEq
    change destination = _ at targetEq
    cases sourceEq
    cases targetEq
    rfl
  | extend head tail induction =>
    exact (finalEnvironment_transport (tail.restrict laws sub) (head.nextEnvironment_restrict laws sub).symm).trans induction

theorem ofNative_transport {env' : Environment p q change rank} (same : env = env')
    (before : SignatureNativeFieldCubes.Trace leftFields rightFields source target env) :
    ofNative rule (same ▸ before : SignatureNativeFieldCubes.Trace leftFields rightFields source target env') =
      (same ▸ ofNative rule before : Trace rule leftFields rightFields source target env') := by
  cases same
  rfl

theorem ofNative_restrict (before : SignatureNativeFieldCubes.Trace leftFields rightFields source target env)
    {degree : Nat} (sub : CubeSub rank degree) :
    (ofNative rule before).restrict laws sub = ofNative rule (before.restrict sub) := by
  induction before with
  | empty => rfl
  | extend head tail induction =>
    let lifted := Step.native (rule := rule) (head.restrict sub)
    let align := (head.nextEnvironment_restrict sub).symm
    have proof := (congrArg (fun continuation => (align ▸ continuation)) induction).trans
      (ofNative_transport (rule := rule) align (tail.restrict sub)).symm
    exact congrArg (Trace.extend lifted) proof

end Trace

section Spaces

variable {written : RawSignature} {leftFields : Fields sourceHost first written} {rightFields : Fields targetHost next written}
  (source : OverMap (basePrefix leftFields) p) (target : OverMap (basePrefix rightFields) q) (change : Map X Y)

def traces : Presheaf.{u+2} where
  At rank := (env : Environment p q change rank) × Trace rule leftFields rightFields source target env
  restrict cube sub := ⟨cube.1.restrict sub, cube.2.restrict laws sub⟩
  identity cube := Sigma.ext cube.1.restrict_id (cube.2.restrict_id laws)
  compose cube one two := Sigma.ext (cube.1.restrict_compose one two) (cube.2.restrict_compose laws one two)
  congruent := by
    intro d e cube one two same
    exact Sigma.ext (cube.1.restrict_congruent same) (cube.2.restrict_congruent laws same)

def finish : Map (traces laws source target change) (SignatureNativeFieldCubes.outgoing source target change) where
  apply cube := cube.2.finalEnvironment
  natural cube sub := (cube.2.finalEnvironment_restrict laws sub).symm

def tracesOver (initial : SignatureNativeAlgebraFieldMaps.Environment p q change) : Presheaf.{u+2} where
  At rank := {cube : (traces laws source target change).At rank // cube.1 = Environment.ofFixed rank initial}
  restrict cube sub := ⟨(traces laws source target change).restrict cube.val sub,
    (congrArg (fun environment => Environment.restrict environment sub) cube.property).trans
      (Environment.ofFixed_restrict initial sub)⟩
  identity cube := Subtype.ext ((traces laws source target change).identity cube.val)
  compose cube one two := Subtype.ext ((traces laws source target change).compose cube.val one two)
  congruent := by
    intro d e cube one two same
    exact Subtype.ext ((traces laws source target change).congruent cube.val same)

/-- The existing comparison is included with the same cubes, native field witnesses,
    and exact lexical restrictions. -/
def includeNative : Map (SignatureNativeFieldCubes.traces source target change) (traces laws source target change) where
  apply cube := ⟨cube.1, Trace.ofNative rule cube.2⟩
  natural cube sub := Sigma.ext rfl (heq_of_eq (Trace.ofNative_restrict laws cube.2 sub))

end Spaces

end
end NatCubical.Glue.Sections.SignatureNativeFieldTraceExtension
