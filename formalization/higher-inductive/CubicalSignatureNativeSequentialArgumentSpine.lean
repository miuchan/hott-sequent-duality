import CubicalSignatureNativeCommonArgumentSpine
import CubicalSignatureNativeLocalizedPointSelection

namespace NatCubical.Glue.Sections.SignatureNativeSequentialArgumentSpine

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativePrefixSharedResolutions (Resolution combine)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeInstalledUniverseSpines (Cursor Operands Operand apply)
open SignatureNativeCommonArgumentSpine (Payload LocalPayload Cut ResolvedCursor startCursor cuts)
open SignatureNativeMixedRecipeCompiler (Opening Positive)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

def identitySelection (site : Site P.paths scope) : Selection site :=
  ⟨combine [], P.generated_supported site.generated, fun _ => Map.identityMap _, fun _ => rfl⟩

/-- The chosen lift of a genuinely dependent later resolution projects
    to the already selected earlier point in every model. -/
structure Refinement (previous : Selection site) where
  resolution : Resolution previous.resolution.arity
  supported : P.Supported resolution.arity
  select : ∀ X, Map (site.input.space X) (resolution.arity.space X)
  over : ∀ X, (select X).thenMap (resolution.toArgument.map X) = previous.select X

namespace Refinement

def ofSection (previous : Selection site) (resolution : Resolution previous.resolution.arity)
    (supported : P.Supported resolution.arity)
    (lift : ∀ X, Map (previous.resolution.arity.space X) (resolution.arity.space X))
    (sectionAt : ∀ X, (lift X).thenMap (resolution.toArgument.map X) = Map.identityMap _) : Refinement previous :=
  ⟨resolution, supported, fun X => (previous.select X).thenMap (lift X),
    fun X => congrArg (previous.select X).thenMap (sectionAt X)⟩

variable {previous : Selection site} (next : Refinement previous)

def selection : Selection site :=
  previous.extend next.resolution next.supported next.select next.over

/-- Carry the actual earlier observation through the strict projection. -/
theorem selected_reads {T : Shape P.paths} (payload : Morphism previous.resolution.arity T) (X : P.models.Obj) :
    (next.selection.select X).thenMap ((next.resolution.toArgument.thenMap payload).map X) =
      (previous.select X).thenMap (payload.map X) :=
  Selection.extend_reads previous next.resolution next.supported next.select next.over payload X

def pullPayload (payload : Payload previous.resolution.toArgument) : Payload next.selection.resolution.toArgument :=
  Payload.pull next.selection.resolution.toArgument payload next.resolution.toArgument rfl

theorem pullPayload_reads (payload : Payload previous.resolution.toArgument) (X : P.models.Obj) :
    (next.selection.select X).thenMap ((next.pullPayload payload).value.map X) =
      (previous.select X).thenMap (payload.value.map X) :=
  next.selected_reads payload.value X

def pullLocalPayload (payload : LocalPayload previous.resolution.arity) : LocalPayload next.selection.resolution.arity :=
  payload.pull next.resolution.toArgument

/-- A local family retains its selected universal payload when a still
    later resolution is introduced. -/
theorem pullLocalPayload_reads (argument : LocalPayload previous.resolution.arity) (X : P.models.Obj) :
    (next.selection.select X).thenMap (((next.pullLocalPayload argument).value.map X).thenMap
      (Russell.classifyTotal ((next.pullLocalPayload argument).family.family X)).value) =
    (previous.select X).thenMap ((argument.value.map X).thenMap (Russell.classifyTotal (argument.family.family X)).value) :=
  (congrArg (next.selection.select X).thenMap (argument.pull_observes next.resolution.toArgument X)).trans
    (congrArg (fun map => map.thenMap ((argument.value.map X).thenMap (Russell.classifyTotal (argument.family.family X)).value))
      (next.over X))

def pullCut : Cut previous.resolution.toArgument → Cut next.selection.resolution.toArgument
  | .ordinary argument => .ordinary argument
  | .localized source payload => .localized source (next.pullPayload payload)
  | .localPayload source payload => .localPayload source (next.pullLocalPayload payload)

theorem pullCut_operand (argument : Cut previous.resolution.toArgument) : (next.pullCut argument).operand = argument.operand := by
  cases argument <;> rfl

theorem pullCut_payload (source : RawTerm) (argument : Payload previous.resolution.toArgument) :
    next.pullCut (.localized source argument) =
      .localized source (Payload.pull next.selection.resolution.toArgument argument next.resolution.toArgument rfl) := rfl

end Refinement

variable (restriction : Restriction Q P) {earlier : Scope.{u}} (location : Site Q.paths earlier)

/-- The installed opening reached so far, with each already consumed
    written cut stored on its current whole resolution. -/
structure State where
  selection : Selection site
  cursor : ResolvedCursor (scope := scope) restriction selection.resolution.arity location
  history : List (Cut selection.resolution.toArgument)

namespace State

variable {restriction location}

def start (selection : Selection site) (cursor : Cursor restriction location site) : State (site := site) restriction location :=
  ⟨selection, startCursor selection.resolution.toArgument restriction cursor, []⟩

def source (state : State (site := site) restriction location) (head : RawTerm) : RawTerm :=
  apply head (state.history.map (·.operand))

variable (state : State (site := site) restriction location) (next : Refinement state.selection)

/-- Add a genuinely dependent resolution by pulling the reached cursor and
    all previously consumed payloads through its original `toArgument`. -/
def refine : State (site := site) restriction location :=
  ⟨next.selection, ⟨next.resolution.toArgument.thenMap state.cursor.arity, state.cursor.base⟩,
    state.history.map next.pullCut⟩

theorem refine_base : (state.refine next).cursor.base = state.cursor.base := rfl

theorem refine_arity : (state.refine next).cursor.arity = next.resolution.toArgument.thenMap state.cursor.arity := rfl

theorem refine_history : (state.refine next).history = state.history.map next.pullCut := rfl

theorem refine_history_operands : (state.refine next).history.map (·.operand) = state.history.map (·.operand) := by
  calc
    _ = state.history.map (fun cut => (next.pullCut cut).operand) := List.map_map
    _ = _ := congrArg (fun read => state.history.map read) (funext next.pullCut_operand)

theorem refine_reads (X : P.models.Obj) :
    ((state.refine next).selection.select X).thenMap ((state.refine next).cursor.arity.map X) =
      (state.selection.select X).thenMap (state.cursor.arity.map X) :=
  next.selected_reads state.cursor.arity X

theorem refine_source (head : RawTerm) : (state.refine next).source head = state.source head :=
  congrArg (apply head) (state.refine_history_operands next)

end State

variable {restriction location}

/-- A positive argument either uses the original strict operands, reads
    a whole value on the reached resolution, or introduces an actual
    further resolution before supplying its whole value. -/
inductive PositiveRead (state : State (site := site) restriction location) (source : RawTerm) where
  | ordinary
  | localized (payload : Payload state.selection.resolution.toArgument)
  | localPayload (payload : LocalPayload state.selection.resolution.arity)
  | refined (refinement : Refinement state.selection) (payload : Payload refinement.selection.resolution.toArgument)
  | refinedLocal (refinement : Refinement state.selection) (payload : LocalPayload refinement.selection.resolution.arity)

abbrev Reader (restriction : Restriction Q P) :=
  ∀ {earlier : Scope.{u}} {location : Site Q.paths earlier} {written : RawTerm}
    {code : Term earlier.total russellUniverse.{u}},
    (state : State (site := site) restriction location) → Positive host location written code →
    (source : RawTerm) → Option (PositiveRead state source)

private def prepare {state : State (site := site) restriction location} {source : RawTerm} :
    PositiveRead state source → ((prepared : State (site := site) restriction location) × Cut prepared.selection.resolution.toArgument)
  | .ordinary => ⟨state, .ordinary (.positive source)⟩
  | .localized argument => ⟨state, .localized source argument⟩
  | .localPayload argument => ⟨state, .localPayload source argument⟩
  | .refined refinement argument => ⟨state.refine refinement, .localized source argument⟩
  | .refinedLocal refinement argument => ⟨state.refine refinement, .localPayload source argument⟩

private theorem prepare_operand {state : State (site := site) restriction location} {source : RawTerm}
    (read : PositiveRead state source) : (prepare read).2.operand = .positive source := by
  cases read <;> rfl

private theorem prepare_history {state : State (site := site) restriction location} {source : RawTerm}
    (read : PositiveRead state source) :
    (prepare read).1.history.map (·.operand) = state.history.map (·.operand) := by
  cases read with
  | ordinary => rfl
  | localized => rfl
  | localPayload => rfl
  | refined next _ | refinedLocal next _ => exact state.refine_history_operands next

variable (coordinates : restriction.Coordinates) (operands : Operands host site)
  {written : RawType} {formed : TypeForm earlier.total} {recipe : Recipe host earlier written formed}
  {lastScope : Scope.{u}} {lastSite : Site Q.paths lastScope}
  {lastType : RawType} {lastForm : TypeForm lastScope.total} {terminal : Recipe host lastScope lastType lastForm}

private def advance (step : Opening host Q recipe location terminal lastSite)
    (state : State (site := site) restriction location) (argument : Cut state.selection.resolution.toArgument) :
    Option (State (site := site) restriction lastSite) :=
  (cuts state.selection.resolution.toArgument restriction coordinates operands step state.cursor [argument]).map fun reached =>
    ⟨state.selection, reached, state.history ++ [argument]⟩

private theorem advance_history (step : Opening host Q recipe location terminal lastSite)
    (state : State (site := site) restriction location) (argument : Cut state.selection.resolution.toArgument)
    {result : State (site := site) restriction lastSite} (accepted : advance coordinates operands step state argument = some result) :
    result.history.map (·.operand) = state.history.map (·.operand) ++ [argument.operand] := by
  unfold advance at accepted
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp accepted
  rw [List.map_append]
  rfl

variable (restriction) (steps : Opening host Q recipe location terminal lastSite)
  (reader : Reader (host := host) (site := site) restriction)

/-- Continue the same installed opening at every position. Only a later
    positive cut can introduce a dependent resolution. Ordinary external
    cuts keep their existing checked token and current external map. -/
def run : State (site := site) restriction location → List Operand → Option (State (site := site) restriction lastSite) := by
  induction steps with
  | done => exact fun state arguments => match arguments with
    | [] => some state
    | _ :: _ => none
  | positive checked tail chosen _ next =>
    exact fun state arguments => match arguments with
      | .positive source :: remaining => (reader state chosen source).bind fun checkedArgument =>
        let prepared := prepare checkedArgument
        (advance coordinates operands (.positive checked tail chosen (.done tail chosen.opened)) prepared.1 prepared.2).bind fun entered =>
          next entered remaining
      | _ => none
  | external location checked tail _ next =>
    exact fun state arguments => match arguments with
      | .external token :: remaining =>
        (advance coordinates operands (.external location checked tail (.done tail (location.externalBinder _)))
          state (.ordinary (.external token))).bind fun entered => next entered remaining
      | _ => none

/-- Any successful traversal has retained every original written cut in
    source order, even if later resolutions have pulled all prior values. -/
theorem run_history {state : State (site := site) restriction location} {arguments : List Operand}
    {finished : State (site := site) restriction lastSite}
    (accepted : run restriction coordinates operands steps reader state arguments = some finished) :
    finished.history.map (·.operand) = state.history.map (·.operand) ++ arguments := by
  induction steps generalizing arguments with
  | done =>
    cases arguments with
    | nil =>
      cases accepted
      rw [List.append_nil]
    | cons => cases accepted
  | positive checked tail chosen inner next =>
    cases arguments with
    | nil => cases accepted
    | cons argument remaining =>
      cases argument with
      | external => cases accepted
      | positive written =>
        simp only [run] at accepted
        obtain ⟨found, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨entered, cut, accepted⟩ := Option.bind_eq_some_iff.mp accepted
        exact (next accepted).trans ((congrArg (· ++ remaining)
          (advance_history coordinates operands (.positive checked tail chosen (.done tail chosen.opened))
            (prepare found).1 (prepare found).2 cut)).trans (by
              rw [prepare_history found, prepare_operand found, List.append_assoc]
              rfl))
  | external location checked tail inner next =>
    cases arguments with
    | nil => cases accepted
    | cons argument remaining =>
      cases argument with
      | positive => cases accepted
      | external token =>
        simp only [run] at accepted
        obtain ⟨entered, cut, accepted⟩ := Option.bind_eq_some_iff.mp accepted
        exact (next accepted).trans ((congrArg (· ++ remaining)
          (advance_history coordinates operands (.external location checked tail (.done tail (location.externalBinder _)))
            state (.ordinary (.external token)) cut)).trans (by rw [List.append_assoc]; rfl))

theorem run_consumes {state : State (site := site) restriction location} {arguments : List Operand}
    {finished : State (site := site) restriction lastSite}
    (accepted : run restriction coordinates operands steps reader state arguments = some finished) :
    arguments.length = steps.depth := by
  induction steps generalizing arguments with
  | done =>
    cases arguments with
    | nil => rfl
    | cons => cases accepted
  | positive _ _ chosen _ next =>
    cases arguments with
    | nil => cases accepted
    | cons argument remaining =>
      cases argument with
      | external => cases accepted
      | positive written =>
        simp only [run] at accepted
        obtain ⟨_, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨_, _, remainingAt⟩ := Option.bind_eq_some_iff.mp accepted
        exact congrArg (· + 1) (next remainingAt)
  | external _ _ _ _ next =>
    cases arguments with
    | nil => cases accepted
    | cons argument remaining =>
      cases argument with
      | positive => cases accepted
      | external =>
        simp only [run] at accepted
        obtain ⟨_, _, remainingAt⟩ := Option.bind_eq_some_iff.mp accepted
        exact congrArg (· + 1) (next remainingAt)

end
end NatCubical.Glue.Sections.SignatureNativeSequentialArgumentSpine
