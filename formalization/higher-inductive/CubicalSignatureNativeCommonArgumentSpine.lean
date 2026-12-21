import CubicalSignatureNativeInstalledUniverseSpines
import CubicalSignatureNativePositiveRelativeFresh

namespace NatCubical.Glue.Sections.SignatureNativeCommonArgumentSpine

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism indices totals projection external)
open SignatureNativePrefixRestrictions (Restriction)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint binder prior)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixDecodedMemberSites (includeTotal liftValue liftValue_over lifted_name)
open SignatureNativePrefixDisplayPresentation (Presentation)
open SignatureNativePrefixExternalBindings (externalMap externalProjection oldInput newParameter)
open SignatureNativePrefixNativePullbackDisplays (actual endpoint)
open SignatureNativeInstalledUniverseSpines (Cursor Operands Operand)
open SignatureNativeMixedRecipeCompiler (Opening Positive)
open SignatureNativeFreshPositiveUniverseTape (restrictedLift restrictedLift_left restrictedLift_right)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureExternalProducts (Argument)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {A R : Shape P.paths} (project : Morphism A site.input)

/-- Each localized argument is its actual strict value on the shared
    arity, with its own interpreted family and full motion. -/
structure Payload where
  family : SignatureNativePrefixCodeLineModels.Endpoint site.input
  motion : Motions family
  value : Morphism A (total family motion)
  over : value.thenMap (SignatureNativePrefixEndpointTotals.projection family motion) = project

namespace Payload

/-- An ordinary argument retains its original section on the shared
    arity through the actual common projection. -/
def ofMember {source : RawTerm} (stored : MemberRead host site source) : Payload project :=
  ⟨stored.type.endpoint, stored.paths, project.thenMap stored.sectionRead.value.native,
    congrArg project.thenMap stored.sectionRead.sectionAt⟩

/-- Carry a previously resolved payload along the exact projection of a
    shared resolution, keeping its original displayed family. -/
def pull {first : Morphism R site.input} (payload : Payload first) (along : Morphism A R)
    (same : along.thenMap first = project) : Payload project :=
  ⟨payload.family, payload.motion, along.thenMap payload.value,
    (congrArg along.thenMap payload.over).trans same⟩

end Payload

/-- A later computation may have its own displayed family on the
    reached arity. Its value is a strict section there. -/
structure LocalPayload (A : Shape P.paths) where
  family : SignatureNativePrefixCodeLineModels.Endpoint A
  motion : Motions family
  value : Morphism A (total family motion)
  over : value.thenMap (SignatureNativePrefixEndpointTotals.projection family motion) = Morphism.id A

namespace LocalPayload

/-- Read an actual value on a further resolution of a local family into
    the pulled display over that resolution's complete evaluated arity. -/
def ofResolved (family : SignatureNativePrefixCodeLineModels.Endpoint A) (motion : Motions family)
    (along : Morphism R A) (value : Morphism R (total family motion))
    (over : value.thenMap (SignatureNativePrefixEndpointTotals.projection family motion) = along) : LocalPayload R :=
  ⟨reindex family along, reindexMotions family along motion,
    liftValue family motion along (Morphism.id _) value over,
    liftValue_over family motion along (Morphism.id _) value over⟩

theorem ofResolved_observes (family : SignatureNativePrefixCodeLineModels.Endpoint A) (motion : Motions family)
    (along : Morphism R A) (value : Morphism R (total family motion))
    (over : value.thenMap (SignatureNativePrefixEndpointTotals.projection family motion) = along) (X : P.models.Obj) :
    (((ofResolved family motion along value over).value).map X).thenMap
      (Russell.classifyTotal ((ofResolved family motion along value over).family.family X)).value =
        (value.map X).thenMap (Russell.classifyTotal (family.family X)).value :=
  lifted_name family motion along (Morphism.id _) value over X

def ofPayload (argument : Payload project) : LocalPayload A :=
  ofResolved argument.family argument.motion project argument.value argument.over

theorem ofPayload_observes (argument : Payload project) (X : P.models.Obj) :
    (((ofPayload project argument).value).map X).thenMap
      (Russell.classifyTotal ((ofPayload project argument).family.family X)).value =
        (argument.value.map X).thenMap (Russell.classifyTotal (argument.family.family X)).value :=
  ofResolved_observes argument.family argument.motion project argument.value argument.over X

/-- Pull the complete section along a later resolution of its own arity. -/
def pull (argument : LocalPayload A) (along : Morphism R A) : LocalPayload R :=
  ofResolved argument.family argument.motion along (along.thenMap argument.value) (congrArg along.thenMap argument.over)

theorem pull_observes (argument : LocalPayload A) (along : Morphism R A) (X : P.models.Obj) :
    (((argument.pull along).value).map X).thenMap (Russell.classifyTotal ((argument.pull along).family.family X)).value =
      (along.map X).thenMap ((argument.value.map X).thenMap (Russell.classifyTotal (argument.family.family X)).value) :=
  ofResolved_observes argument.family argument.motion along (along.thenMap argument.value)
    (congrArg along.thenMap argument.over) X

end LocalPayload

/-- Each distinguished argument remains tied to its written positive
    operand. There can be any number of such positions. -/
inductive Cut where
  | ordinary (operand : Operand)
  | localized (source : RawTerm) (value : Payload project)
  | localPayload (source : RawTerm) (value : LocalPayload A)

def Cut.operand : Cut project → Operand
  | .ordinary operand => operand
  | .localized source _ | .localPayload source _ => .positive source

private abbrev MapArrows {source target : Shape P.paths} (value : ∀ X, Map (source.space X) (target.space X)) :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    ((value X).thenMap (target.change f)) = (source.change f).thenMap (value Y)

private abbrev MapMotion {source target : Shape P.paths} (value : ∀ X, Map (source.space X) (target.space X)) :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (value (P.paths f).apex).thenMap (target.motion f) = (source.motion f).thenMap (applyPaths (value Y))

def checkMorphism {source target : Shape P.paths} (value : ∀ X, Map (source.space X) (target.space X)) :
    Option (Morphism source target) := by
  classical
  exact if preserved : MapArrows value ∧ MapMotion value then some ⟨value, preserved.1, preserved.2⟩ else none

theorem checkMorphism_map {source target : Shape P.paths} {value : ∀ X, Map (source.space X) (target.space X)}
    {native : Morphism source target} (checked : checkMorphism value = some native) : native.map = value := by
  unfold checkMorphism at checked
  split at checked
  · cases Option.some.inj checked
    rfl
  · cases checked

variable (restriction : Restriction Q P) (coordinates : restriction.Coordinates) (operands : Operands host site)

/-- The historical opening reached so far, evaluated on the shared
    argument arity, with its external map from the caller's actual zone. -/
structure ResolvedCursor (A : Shape P.paths) {earlier : Scope.{u}} (location : Site Q.paths earlier) where
  arity : Morphism A (restriction.shape location.input)
  base : Map scope.base earlier.base

def startCursorAt {caller earlier : Scope.{u}} {location : Site Q.paths earlier}
    (base : Map caller.base scope.base) (cursor : Cursor restriction location site) :
    ResolvedCursor (scope := caller) restriction A location :=
  ⟨project.thenMap cursor.arity, base.thenMap cursor.base⟩

def startCursor {earlier : Scope.{u}} {location : Site Q.paths earlier}
    (cursor : Cursor restriction location site) : ResolvedCursor (scope := scope) restriction A location :=
  ⟨project.thenMap cursor.arity, cursor.base⟩

private def displayCast {C : Context.{u}} {left right : Fibrant.{u+1,u} C} (same : left = right) :
    Map left.family.total right.family.total :=
  same ▸ Map.identityMap _

private theorem displayCast_over {C : Context.{u}} {left right : Fibrant.{u+1,u} C} (same : left = right) :
    (displayCast same).thenMap right.family.projection = left.family.projection := by
  cases same
  rfl

private theorem displayCast_observes {C : Context.{u}} {left right : Fibrant.{u+1,u} C} (same : left = right) :
    (displayCast same).thenMap (Russell.classifyTotal right).value = (Russell.classifyTotal left).value := by
  cases same
  rfl

/-- Rechart a section on the actual reached arity. Check both strict
    motion laws for the complete original value in the requested family. -/
def rechartLocal (argument : LocalPayload A)
    (target : SignatureNativePrefixCodeLineModels.Endpoint A) (motion : Motions target) :
    Option (Morphism A (total target motion)) := by
  classical
  exact if agrees : ∀ X, argument.family.family X = target.family X then
    checkMorphism (source := A) (target := total target motion) fun X =>
      (argument.value.map X).thenMap (displayCast (agrees X))
  else none

theorem rechartLocal_observes (argument : LocalPayload A) {target : SignatureNativePrefixCodeLineModels.Endpoint A}
    {motion : Motions target} {selected : Morphism A (total target motion)}
    (found : rechartLocal argument target motion = some selected) (X : P.models.Obj) :
    (selected.map X).thenMap (Russell.classifyTotal (target.family X)).value =
      (argument.value.map X).thenMap (Russell.classifyTotal (argument.family.family X)).value := by
  unfold rechartLocal at found
  split at found
  next agrees =>
    unfold checkMorphism at found
    split at found
    next preserved =>
      cases Option.some.inj found
      exact congrArg (argument.value.map X).thenMap (displayCast_observes (agrees X))
    next absent => cases found
  next absent => cases found

theorem rechartLocal_section (argument : LocalPayload A) {target : SignatureNativePrefixCodeLineModels.Endpoint A}
    {motion : Motions target} {selected : Morphism A (total target motion)}
    (found : rechartLocal argument target motion = some selected) :
    selected.thenMap (SignatureNativePrefixEndpointTotals.projection target motion) = Morphism.id A := by
  unfold rechartLocal at found
  split at found
  next agrees =>
    unfold checkMorphism at found
    split at found
    next preserved =>
      cases Option.some.inj found
      apply Morphism.ext
      funext X
      have projected := congrArg (fun (value : Morphism A A) => value.map X) argument.over
      exact (congrArg (argument.value.map X).thenMap (displayCast_over (agrees X))).trans projected
    next absent => cases found
  next absent => cases found

/-- Rechart the original caller-based payload after pulling it to the common arity. -/
def rechart (argument : Payload project)
    (target : SignatureNativePrefixCodeLineModels.Endpoint A) (motion : Motions target) :
    Option (Morphism A (total target motion)) :=
  rechartLocal (LocalPayload.ofPayload project argument) target motion

theorem rechart_observes (argument : Payload project) {target : SignatureNativePrefixCodeLineModels.Endpoint A}
    {motion : Motions target} {selected : Morphism A (total target motion)}
    (found : rechart project argument target motion = some selected) (X : P.models.Obj) :
    (selected.map X).thenMap (Russell.classifyTotal (target.family X)).value =
      (argument.value.map X).thenMap (Russell.classifyTotal (argument.family.family X)).value :=
  (rechartLocal_observes (LocalPayload.ofPayload project argument) found X).trans
    (LocalPayload.ofPayload_observes project argument X)

theorem rechart_section (argument : Payload project) {target : SignatureNativePrefixCodeLineModels.Endpoint A}
    {motion : Motions target} {selected : Morphism A (total target motion)}
    (found : rechart project argument target motion = some selected) :
    selected.thenMap (SignatureNativePrefixEndpointTotals.projection target motion) = Morphism.id A :=
  rechartLocal_section (LocalPayload.ofPayload project argument) found

private def positive {earlier : Scope.{u}} {location : Site Q.paths earlier} {source : RawTerm}
    (cursor : ResolvedCursor (scope := scope) restriction A location) (domain : CodeRead host location source)
    (argument : LocalPayload A) :
    Option (ResolvedCursor (scope := scope) restriction A (location.positiveBinder domain.code domain.index domain.agrees)) := by
  classical
  let index : Morphism A (indices P.paths) := cursor.arity.thenMap (coordinates.index ▸ restriction.morphism domain.index)
  let display := actual (P := P) index
  exact (rechartLocal argument (endpoint index) display.motion).bind fun named =>
    let native := named.thenMap display.read
    let value : Morphism A (restriction.shape (totals Q.paths)) := coordinates.total.symm ▸ native
    let pr := projection Q.paths
    if fits : ∀ X, (cursor.arity.map X).thenMap ((restriction.morphism domain.index).map X) =
        (value.map X).thenMap ((restriction.morphism pr).map X) then
      some ⟨restrictedLift restriction domain.index pr cursor.arity value fits, cursor.base⟩
    else none

def relativeDisplay {earlier : Scope.{u}} {location : Site Q.paths earlier} {source first last : RawTerm}
    (domain : CodeRead host location source) (lower : Endpoint domain first) (upper : Endpoint domain last) :
    Presentation (restriction.morphism (prior domain lower upper)) where
  family X := (SignatureNativePositiveRelativeFresh.display domain lower upper).family (restriction.functor.obj X)
  read X := (SignatureNativePositiveRelativeFresh.display domain lower upper).read (restriction.functor.obj X)
  over X := (SignatureNativePositiveRelativeFresh.display domain lower upper).over (restriction.functor.obj X)

private def relative {earlier : Scope.{u}} {location : Site Q.paths earlier} {source first last : RawTerm}
    (cursor : ResolvedCursor (scope := scope) restriction A location) (domain : CodeRead host location source)
    (lower : Endpoint domain first) (upper : Endpoint domain last) (argument : LocalPayload A) :
    Option (ResolvedCursor (scope := scope) restriction A (binder domain lower upper)) :=
  let carried := relativeDisplay restriction domain lower upper
  let expected := reindex carried.endpoint cursor.arity
  let motion := reindexMotions carried.endpoint cursor.arity carried.motions
  (rechartLocal argument expected motion).map fun member =>
    ⟨(member.thenMap (includeTotal carried.endpoint carried.motions cursor.arity)).thenMap carried.unpack, cursor.base⟩

private def fixedContext (C : Context.{u}) : Morphism (external P.paths C) (restriction.shape (external Q.paths C)) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves _ := rfl

def externalCut {caller earlier : Scope.{u}} {location : Site Q.paths earlier}
    (parameter : Morphism A (external P.paths caller.base))
    (cursor : ResolvedCursor (scope := caller) restriction A location) (domain : Fibrant.{u+1,u} earlier.base) (token : Nat) :
    Option (ResolvedCursor (scope := caller) restriction A (location.externalBinder domain)) := by
  classical
  exact (host.external.term caller.base token).bind fun argument =>
    if names : argument.1 = domain.reindex cursor.base then
      let chosen : Argument (domain.reindex cursor.base) := names ▸ argument.2
      let name := SignatureLargeApplication.externalArgument cursor.base domain chosen
      let value := (parameter.thenMap (externalMap name.name)).thenMap (fixedContext restriction domain.family.total)
      if fits : ∀ X, (cursor.arity.map X).thenMap ((restriction.morphism location.parameter).map X) =
          (value.map X).thenMap ((restriction.morphism (externalProjection domain)).map X) then
        some ⟨restrictedLift restriction location.parameter (externalProjection domain) cursor.arity value fits, name.name⟩
      else none
    else none

/-- A checked external token at the actual caller zone enters the
    original binder, preserving the earlier arity and the named value. -/
theorem externalCut_replays {caller earlier : Scope.{u}} {location : Site Q.paths earlier}
    (parameter : Morphism A (external P.paths caller.base))
    (cursor : ResolvedCursor (scope := caller) restriction A location) (domain : Fibrant.{u+1,u} earlier.base)
    {token : Nat} {argument : Argument (domain.reindex cursor.base)}
    (checked : host.external.term caller.base token = some ⟨_, argument⟩)
    (over : ∀ X, (cursor.arity.map X).thenMap ((restriction.morphism location.parameter).map X) =
      (parameter.map X).thenMap cursor.base) :
    ∃ entered : ResolvedCursor (scope := caller) restriction A (location.externalBinder domain),
      externalCut (host := host) restriction parameter cursor domain token = some entered ∧
      entered.base = (SignatureLargeApplication.externalArgument cursor.base domain argument).name ∧
      (∀ X, (entered.arity.map X).thenMap ((restriction.morphism (oldInput location.parameter domain)).map X) = cursor.arity.map X) ∧
      ∀ X, (entered.arity.map X).thenMap ((restriction.morphism (newParameter location.parameter domain)).map X) =
        (parameter.map X).thenMap (SignatureLargeApplication.externalArgument cursor.base domain argument).name := by
  classical
  let named := SignatureLargeApplication.externalArgument cursor.base domain argument
  let value := (parameter.thenMap (externalMap named.name)).thenMap (fixedContext restriction domain.family.total)
  have fits : ∀ X, (cursor.arity.map X).thenMap ((restriction.morphism location.parameter).map X) =
      (value.map X).thenMap ((restriction.morphism (externalProjection domain)).map X) := by
    intro X
    apply (over X).trans
    apply Map.equal_of_apply_eq
    intro d point
    exact (SignatureLargeApplication.externalArgument_at cursor.base domain argument (parameter.map X |>.apply point)).symm
  refine ⟨⟨restrictedLift restriction location.parameter (externalProjection domain) cursor.arity value fits, named.name⟩,
    ?_, rfl, ?_, ?_⟩
  · unfold externalCut
    rw [checked, Option.bind_some, dite_eq_left rfl]
    exact dite_eq_left fits
  · intro X
    exact restrictedLift_left restriction location.parameter (externalProjection domain) cursor.arity value fits X
  · intro X
    exact restrictedLift_right restriction location.parameter (externalProjection domain) cursor.arity value fits X

private def positiveValue : Cut project → Option (LocalPayload A)
  | .ordinary (.positive source) => (operands source).map fun selected =>
      LocalPayload.ofPayload project (Payload.ofMember project selected)
  | .localized _ argument => some (LocalPayload.ofPayload project argument)
  | .localPayload _ argument => some argument
  | .ordinary (.external _) => none

variable {earlier : Scope.{u}} {location : Site Q.paths earlier} {written : RawType} {formed : TypeForm earlier.total}
  {recipe : Recipe host earlier written formed} {lastScope : Scope.{u}} {lastSite : Site Q.paths lastScope}
  {terminal : RawType} {lastForm : TypeForm lastScope.total} {lastRecipe : Recipe host lastScope terminal lastForm}
  (steps : Opening host Q recipe location lastRecipe lastSite)

/-- Read each external token at the caller's actual external zone and
    keep the native cursor on the complete supported arity. -/
def cutsAt {caller : Scope.{u}} (parameter : Morphism A (external P.paths caller.base)) :
    ResolvedCursor (scope := caller) restriction A location → List (Cut project) →
    Option (ResolvedCursor (scope := caller) restriction A lastSite) := by
  induction steps with
  | done => exact fun cursor cuts => match cuts with
    | [] => some cursor
    | _ :: _ => none
  | positive _ _ selected _ next =>
    exact fun cursor cuts => match cuts with
    | [] => none
    | cut :: remaining => (positiveValue project operands cut).bind fun argument =>
      match selected with
      | .fibre domain => (positive restriction coordinates cursor domain argument).bind fun entered => next entered remaining
      | .relative domain lower upper => (relative restriction cursor domain lower upper argument).bind fun entered => next entered remaining
  | external _ _ _ _ next =>
    exact fun cursor cuts => match cuts with
    | .ordinary (.external token) :: remaining =>
      (externalCut (host := host) restriction parameter cursor _ token).bind fun entered => next entered remaining
    | _ => none

theorem cutsAt_external {caller : Scope.{u}} (parameter : Morphism A (external P.paths caller.base))
    {typeToken token : Nat} {domain : Fibrant.{u+1,u} earlier.base} {body : RawType}
    {codomain : TypeForm (earlier.underExternal domain).total} (read : host.external.type earlier.base typeToken = some domain)
    {tail : Recipe host (earlier.underExternal domain) body codomain}
    (next : Opening host Q tail (location.externalBinder domain) lastRecipe lastSite)
    (cursor : ResolvedCursor (scope := caller) restriction A location) (remaining : List (Cut project)) :
    cutsAt project restriction coordinates operands (.external location read tail next) parameter cursor
      (.ordinary (.external token) :: remaining) =
    (externalCut (host := host) restriction parameter cursor domain token).bind fun entered =>
      cutsAt project restriction coordinates operands next parameter entered remaining := rfl

def cuts : ResolvedCursor (scope := scope) restriction A location → List (Cut project) →
    Option (ResolvedCursor (scope := scope) restriction A lastSite) :=
  cutsAt project restriction coordinates operands steps (project.thenMap site.parameter)

private theorem cutsAt_consume {caller : Scope.{u}} (parameter : Morphism A (external P.paths caller.base))
    {cursor : ResolvedCursor (scope := caller) restriction A location}
    {arguments : List (Cut project)} {finished : ResolvedCursor (scope := caller) restriction A lastSite}
    (selected : cutsAt project restriction coordinates operands steps parameter cursor arguments = some finished) :
    arguments.length = steps.depth := by
  induction steps generalizing arguments with
  | done =>
    cases arguments with
    | nil => rfl
    | cons => cases selected
  | positive _ _ chosen _ next =>
    cases arguments with
    | nil => cases selected
    | cons cut remaining =>
      simp only [cutsAt] at selected
      obtain ⟨argument, _, selected⟩ := Option.bind_eq_some_iff.mp selected
      cases chosen with
      | fibre =>
        obtain ⟨_, _, entered⟩ := Option.bind_eq_some_iff.mp selected
        exact congrArg (· + 1) (next entered)
      | relative =>
        obtain ⟨_, _, entered⟩ := Option.bind_eq_some_iff.mp selected
        exact congrArg (· + 1) (next entered)
  | external _ _ _ _ next =>
    cases arguments with
    | nil => cases selected
    | cons cut remaining =>
      cases cut with
      | localized | localPayload => cases selected
      | ordinary operand =>
        cases operand with
        | positive => cases selected
        | external =>
          simp only [cutsAt] at selected
          obtain ⟨_, _, entered⟩ := Option.bind_eq_some_iff.mp selected
          exact congrArg (· + 1) (next entered)

/-- Follow the original installed opening to its terminal arity, with
    every supplied argument evaluated on the same whole shared arity. -/
def specialize (cursor : Cursor restriction location site) (arguments : List (Cut project)) :
    Option (Morphism A (restriction.shape lastSite.input)) :=
  (cuts project restriction coordinates operands steps (startCursor project restriction cursor) arguments).map (·.arity)

def specializeAt {caller : Scope.{u}} (parameter : Morphism A (external P.paths caller.base))
    (base : Map caller.base scope.base) (cursor : Cursor restriction location site) (arguments : List (Cut project)) :
    Option (Morphism A (restriction.shape lastSite.input)) :=
  (cutsAt (caller := caller) project restriction coordinates operands steps parameter
    (startCursorAt (caller := caller) project restriction base cursor) arguments).map (·.arity)

theorem specializeAt_original (cursor : Cursor restriction location site) (arguments : List (Cut project)) :
    specializeAt (caller := scope) project restriction coordinates operands steps (project.thenMap site.parameter)
      (Map.identityMap scope.base) cursor arguments = specialize project restriction coordinates operands steps cursor arguments := rfl

theorem specializeAt_consumes {caller : Scope.{u}} (parameter : Morphism A (external P.paths caller.base))
    (base : Map caller.base scope.base) (cursor : Cursor restriction location site) {arguments : List (Cut project)}
    {arity : Morphism A (restriction.shape lastSite.input)}
    (accepted : specializeAt (caller := caller) project restriction coordinates operands steps parameter base cursor arguments = some arity) :
    arguments.length = steps.depth := by
  unfold specializeAt at accepted
  obtain ⟨_, complete, _⟩ := Option.map_eq_some_iff.mp accepted
  exact cutsAt_consume project restriction coordinates operands steps parameter complete

theorem specialize_consumes (cursor : Cursor restriction location site) {arguments : List (Cut project)}
    {arity : Morphism A (restriction.shape lastSite.input)}
    (accepted : specialize project restriction coordinates operands steps cursor arguments = some arity) :
    arguments.length = steps.depth := by
  unfold specialize at accepted
  obtain ⟨_, complete, _⟩ := Option.map_eq_some_iff.mp accepted
  exact cutsAt_consume project restriction coordinates operands steps (project.thenMap site.parameter) complete

end
end NatCubical.Glue.Sections.SignatureNativeCommonArgumentSpine
