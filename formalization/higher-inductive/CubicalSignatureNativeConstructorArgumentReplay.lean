import CubicalSignatureNativeCoherentConstructorCalls

namespace NatCubical.Glue.Sections.SignatureNativeCoherentConstructorCalls

open BoundSides (CubeSub)
open SignatureAlgebraMapCubes (Parameters time)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsTerminalSpines (Applied Cursor ExternalInput PositiveInput Spine)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeTelescopeTransport (Arguments Decoded Transport nativeArguments)
open SignatureSurface (Term)

universe u

noncomputable section

/-- A position visits the incoming context or descends through a particular
    checked dependent cut. Visiting the body immediately after a cut reads
    the selected argument, including the actual occurrence of an external cut. -/
inductive ArgumentPosition : ∀ {A : Context.{u}}, TypeForm A → Type (u+2) where
  | here {A : Context.{u}} {form : TypeForm A} : ArgumentPosition form
  | positive {A : Context.{u}} {code : Term A russellUniverse.{u}} {body : TypeForm (Decoded code).total} :
      ArgumentPosition body → ArgumentPosition (.inductiveProduct code body)
  | external {A : Context.{u}} {domain : Fibrant.{u+1,u} A} {body : TypeForm domain.family.total} :
      ArgumentPosition body → ArgumentPosition (.externalProduct domain body)

namespace ArgumentPosition

def context : ∀ {A : Context.{u}} {form : TypeForm A}, ArgumentPosition form → Context.{u}
  | A, _, .here => A
  | _, _, .positive rest => context rest
  | _, _, .external rest => context rest

end ArgumentPosition

/-- Read just the actual chosen natural name at a typed cut position.
    The original term derivations remain on the two checked tapes. -/
def argumentName {Ω : Context.{u}} : ∀ {A : Context.{u}} {form : TypeForm A} {p : Map Ω A},
    Arguments Ω form p → (position : ArgumentPosition form) → Map Ω position.context
  | _, _, p, _, .here => p
  | _, _, _, .positive _ tail, .positive rest => argumentName tail rest
  | _, _, _, .external _ tail, .external rest => argumentName tail rest
  | _, _, _, .leaf impossible, .positive _ => by cases impossible
  | _, _, _, .leaf impossible, .external _ => by cases impossible

theorem argumentName_here {Ω A : Context.{u}} {form : TypeForm A} {p : Map Ω A} (source : Arguments Ω form p) :
    argumentName source .here = p := by
  cases source <;> rfl

namespace ArgumentCoherence

variable {Ω A B : Context.{u}} {first : TypeForm A} {next : TypeForm B}
  {change : Map A B} {p : Map Ω A} {q : Map Ω B} {transport : Transport first next change}
  {source : Arguments Ω first p} {target : Arguments Ω next q}

theorem push_names (matched : ArgumentCoherence Ω transport source target) :
    ∀ position : ArgumentPosition next,
      argumentName (Arguments.push transport source) position = argumentName target position := by
  induction matched with
  | @leaf _ _ _ _ _ _ _ _ stop _ _ named =>
    cases stop <;> intro position <;> cases position <;> exact named
  | positive named tail induction =>
    intro position
    cases position with
    | here => exact (ArgumentCoherence.positive named tail).parameters
    | positive rest => exact induction rest
  | external named tail induction =>
    intro position
    cases position with
    | here => exact (ArgumentCoherence.external named tail).parameters
    | external rest => exact induction rest

theorem of_push_names
    (names : ∀ position : ArgumentPosition next,
      argumentName (Arguments.push transport source) position = argumentName target position) :
    ArgumentCoherence Ω transport source target := by
  induction transport with
  | leaf before after =>
    cases before <;> cases after <;> cases source <;> cases target <;> exact .leaf (names .here)
  | positive domain rest induction =>
    cases source with
    | leaf impossible => cases impossible
    | positive operand tail =>
      cases target with
      | leaf impossible => cases impossible
      | positive chosen nextTail =>
        refine .positive ?_ (induction (fun position => names (.positive position)))
        have head := names (.positive .here)
        change argumentName (Arguments.push rest tail) .here = argumentName nextTail .here at head
        simpa only [argumentName_here, ArgumentPosition.context] using head
  | external domain rest induction =>
    cases source with
    | leaf impossible => cases impossible
    | external operand tail =>
      cases target with
      | leaf impossible => cases impossible
      | external chosen nextTail =>
        refine .external ?_ (induction (fun position => names (.external position)))
        have head := names (.external .here)
        change argumentName (Arguments.push rest tail) .here = argumentName nextTail .here at head
        simpa only [argumentName_here, ArgumentPosition.context] using head

/-- Equality of the transported and checked names at the actual positions
    is the entire compatibility criterion for a dependent argument tape. -/
theorem iff_push_names : ArgumentCoherence Ω transport source target ↔
    ∀ position : ArgumentPosition next,
      argumentName (Arguments.push transport source) position = argumentName target position :=
  ⟨push_names, of_push_names⟩

theorem identity {A : Context.{u}} {form : TypeForm A} {p : Map Ω A} (arguments : Arguments Ω form p) :
    ArgumentCoherence Ω (Transport.id form) arguments arguments := by
  induction arguments with
  | leaf stop => cases stop <;> exact .leaf rfl
  | positive _ _ induction => exact .positive rfl induction
  | external _ _ induction => exact .external rfl induction

end ArgumentCoherence

section Weakening

variable {Ω Ξ A B : Context.{u}} {first : TypeForm A} {next : TypeForm B} {p : Map Ω A}

theorem argumentName_weaken (source : Arguments Ω first p) (along : Map Ξ Ω) (position : ArgumentPosition first) :
    argumentName (source.weaken along) position = along.thenMap (argumentName source position) := by
  induction source with
  | leaf stop => cases stop <;> cases position <;> rfl
  | positive operand tail induction => cases position with
    | here => rfl
    | positive rest => exact induction rest
  | external operand tail induction => cases position with
    | here => rfl
    | external rest => exact induction rest

/-- Transport and weakening commute at every observation, retaining the
    checked derivations on both tapes even when their syntax differs. -/
theorem argumentName_push_weaken {change : Map A B} (transport : Transport first next change)
    (source : Arguments Ω first p) (along : Map Ξ Ω) (position : ArgumentPosition next) :
    argumentName (Arguments.push transport (source.weaken along)) position =
      along.thenMap (argumentName (Arguments.push transport source) position) := by
  induction transport with
  | leaf _ after => cases after <;> cases position <;> rfl
  | positive domain rest induction =>
    cases source with
    | leaf impossible => cases impossible
    | positive operand tail => cases position with
      | here => rfl
      | positive residual => exact induction tail residual
  | external domain rest induction =>
    cases source with
    | leaf impossible => cases impossible
    | external operand tail => cases position with
      | here => rfl
      | external residual => exact induction tail residual

end Weakening

section SelectedCuts

variable {host : Host.{u}} {current frame : Scope.{u}} {head : RawTerm} {written : RawType}

/-- The first positive observation is the original member selected by
    conversion in the actual positive cut. -/
theorem selected_positive_name {codeSource argument : RawTerm} {code : Term frame.total russellUniverse.{u}}
    {read : RawTerm.code host frame codeSource = some code} {body : TypeForm (Decoded code).total}
    {recipe : Recipe host (frame.decoded code) written body} {rest : Spine host recipe}
    {cursor : Cursor host current (.inductiveProduct code body) head} (input : PositiveInput cursor argument)
    (checked : Applied host current rest input.next) :
    argumentName (nativeArguments (Applied.positive (read := read) input checked)) (.positive .here) = input.argumentAt.name :=
  argumentName_here (nativeArguments checked)

/-- The first external observation is the original named argument at the
    combined-context domain selected by the written token. -/
theorem selected_external_name {domainToken argument : Nat} {domain : Fibrant.{u+1,u} frame.base}
    {read : host.external.type frame.base domainToken = some domain} {body : TypeForm (frame.underExternal domain).total}
    {recipe : Recipe host (frame.underExternal domain) written body} {rest : Spine host recipe}
    {cursor : Cursor host current (.externalProduct (domain.reindex frame.parameters) body) head}
    (input : ExternalInput cursor argument) (checked : Applied host current rest input.next) :
    argumentName (nativeArguments (Applied.external (read := read) input checked)) (.external .here) = input.argumentAt.name :=
  argumentName_here (nativeArguments checked)

end SelectedCuts

section CheckedReplay

variable {sourceHost targetHost : Host.{u}} {current shifted first next : Scope.{u}}
  {written targetWritten : RawType} {firstForm : TypeForm first.total} {nextForm : TypeForm next.total}
  {firstRecipe : Recipe sourceHost first written firstForm} {nextRecipe : Recipe targetHost next targetWritten nextForm}
  (source : CheckedCall (current := current) firstRecipe) (target : CheckedCall (current := shifted) nextRecipe)
  {change : Map first.total next.total} (transport : Transport firstForm nextForm change)
  {Ω : Context.{u}} (sample : Map Ω current.total) (targetSample : Map Ω shifted.total)

/-- At every typed position, compare actual names from the two original
    checked tapes. The source tape is transported before any probe is supplied. -/
def ReplaysArguments : Prop := ∀ (position : ArgumentPosition nextForm) {d : Nat} (point : Ω.At d),
  (argumentName (Arguments.push transport (nativeArguments source.accepted)) position).apply (sample.apply point) =
    (argumentName (nativeArguments target.accepted) position).apply (targetSample.apply point)

/-- Per-position rules suffice to rebuild the full dependent argument
    certificate on the actual accepted calls. -/
theorem checked_arguments_iff :
    ArgumentCoherence Ω transport (source.arguments sample) (target.arguments targetSample) ↔
      ReplaysArguments source target transport sample targetSample := by
  constructor
  · intro coherence position d point
    have names := coherence.push_names position
    change argumentName (Arguments.push transport ((nativeArguments source.accepted).weaken sample)) position =
      argumentName ((nativeArguments target.accepted).weaken targetSample) position at names
    rw [argumentName_push_weaken, argumentName_weaken] at names
    exact congrArg (fun name => name.apply point) names
  · intro rereads
    apply ArgumentCoherence.of_push_names
    intro position
    change argumentName (Arguments.push transport ((nativeArguments source.accepted).weaken sample)) position =
      argumentName ((nativeArguments target.accepted).weaken targetSample) position
    rw [argumentName_push_weaken, argumentName_weaken]
    exact Map.equal_of_apply_eq fun point => rereads position point

theorem terminalMap_of_replays (checked : ReplaysArguments source target transport sample targetSample) :
    (source.resultAt sample).parameter.thenMap (terminalMap source target transport) = (target.resultAt targetSample).parameter :=
  terminalMap_exact source target transport sample targetSample ((checked_arguments_iff source target transport sample targetSample).mpr checked)

/-- Rebuild the checked argument comparison at a new probe. In particular this
    holds for arbitrary exterior substitutions of the representing cube. -/
theorem checked_arguments_precompose
    (agrees : ArgumentCoherence Ω transport (source.arguments sample) (target.arguments targetSample))
    {Ξ : Context.{u}} (along : Map Ξ Ω) :
    ArgumentCoherence Ξ transport (source.arguments (along.thenMap sample)) (target.arguments (along.thenMap targetSample)) := by
  let named := (checked_arguments_iff source target transport sample targetSample).mp agrees
  apply (checked_arguments_iff source target transport (along.thenMap sample) (along.thenMap targetSample)).mpr
  intro position d point
  exact named position (along.apply point)

end CheckedReplay

theorem checked_arguments_restrict
    {sourceHost targetHost : Host.{u}} {current shifted first next : Scope.{u}}
    {written targetWritten : RawType} {firstForm : TypeForm first.total} {nextForm : TypeForm next.total}
    {firstRecipe : Recipe sourceHost first written firstForm} {nextRecipe : Recipe targetHost next targetWritten nextForm}
    (source : CheckedCall (current := current) firstRecipe) (target : CheckedCall (current := shifted) nextRecipe)
    {change : Map first.total next.total} (transport : Transport firstForm nextForm change)
    {X : Context.{u}} {rank degree : Nat} {sample : Map (Parameters X rank) current.total}
    {targetSample : Map (Parameters X rank) shifted.total}
    (agrees : ArgumentCoherence (Parameters X rank) transport (source.arguments sample) (target.arguments targetSample))
    (sub : CubeSub rank degree) :
    ArgumentCoherence (Parameters X degree) transport
      (source.arguments ((time X sub).thenMap sample)) (target.arguments ((time X sub).thenMap targetSample)) :=
  checked_arguments_precompose source target transport sample targetSample agrees (time X sub)

end
end NatCubical.Glue.Sections.SignatureNativeCoherentConstructorCalls
