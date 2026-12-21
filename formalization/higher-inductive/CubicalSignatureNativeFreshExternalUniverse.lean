import CubicalSignatureNativeRawExternalCodeApplication
import CubicalSignatureNativeRawTapeCompiler
import CubicalSignatureNativePrefixDecodedDeclarationCertificates

namespace NatCubical.Glue.Sections.SignatureNativeFreshExternalUniverse

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType ExternalTheory)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeGraph)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixUniverseShapes (weaken weakenMap weakenGenerated)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite freshUniverse_endpoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureNativePrefixProductBinderSections (externalOpen_parameter externalOpen_argument actualArgument oldInput)
open SignatureNativeMixedRecipeCompiler (Leaf Lowered Checked Queries compile compile_replays)
open SignatureNativeMixedHeadInstallation (bind earlier chosenGraph freshGraph application_reads_terminal)
open SignatureNativePrefixProductBinderSections (fresh_reads bindExternal fresh_external_beta externalOpen openArgument)
open SignatureNativePrefixProductSpineSections (applyGraph)
open SignatureNativeRawTapeCompiler (Head)
open SignatureNativeRawExternalCodeApplication (Producer Selection readProducer readProducer_replays readSelection readSelection_replays)
open SignatureLargeApplication (externalArgument externalArgument_at)

universe u v w

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} (site : Site P.paths scope)
  {typeToken : Nat} {domain : Fibrant.{u+1,u} scope.base}
  (typeRead : host.external.type scope.base typeToken = some domain)

private abbrev opened := site.externalBinder domain
private abbrev formation := TypeForm.externalProduct (domain.reindex scope.parameters) .universeType
private abbrev boundScope := scope.bind (formation (scope := scope) (domain := domain))
private abbrev fresh := Section.fresh (original := scope) (formation (scope := scope) (domain := domain))

/-- Keep the original external product derivation and its genuine
    universe leaf at the opened argument. -/
def lowered : Lowered (.external typeRead (.universeType (scope.underExternal domain))) site :=
  Lowered.underExternal typeRead (.universeType (scope.underExternal domain))
    (Lowered.finish (Leaf.universe (host := host) (opened site (domain := domain))))

def checked : Checked (host := host) site (.externalProduct typeToken .typeUniverse) :=
  ⟨formation (scope := scope) (domain := domain), _, lowered site typeRead⟩

abbrev head : Head host site (.externalProduct typeToken .typeUniverse) :=
  .lowered (checked site typeRead)

/-- The native function is the lexical variable just installed by this
    exact product head, typed over the original bound parameter map. -/
def producer : Producer host (boundScope (scope := scope) (domain := domain)) (.variable 0) where
  origin := scope.total
  change := (fresh (scope := scope) (domain := domain)).parameter
  domain := domain.reindex scope.parameters
  value := (fresh (scope := scope) (domain := domain)).term
  over := (fresh (scope := scope) (domain := domain)).over
  checked := fresh_reads (formation (scope := scope) (domain := domain))

theorem producer_reads :
    readProducer host (boundScope (scope := scope) (domain := domain)) (.variable 0) =
      some (producer (host := host) (scope := scope) (domain := domain)) :=
  readProducer_replays _

private theorem aligns :
    domain.reindex (boundScope (scope := scope) (domain := domain)).parameters =
      (domain.reindex scope.parameters).reindex (fresh (scope := scope) (domain := domain)).parameter :=
  (domain.reindex_compose scope.parameters (fresh (scope := scope) (domain := domain)).parameter).symm

variable {argumentToken : Nat} {argument : Argument domain}
  (argumentRead : host.external.term scope.base argumentToken = some ⟨domain, argument⟩)

/-- The argument is selected by the actual host reader at the original
    external type. Its pullback agrees with the function's domain. -/
def selection : Selection host (boundScope (scope := scope) (domain := domain)) (.variable 0) argumentToken :=
  ⟨producer, domain, argument, argumentRead, aligns⟩

theorem selection_reads :
    readSelection host (boundScope (scope := scope) (domain := domain)) (.variable 0) argumentToken =
      some (selection argumentRead) :=
  readSelection_replays _

theorem application_checks :
    RawTerm.code host (boundScope (scope := scope) (domain := domain)) (.externalApply (.variable 0) argumentToken) =
      some (selection argumentRead).code :=
  (selection argumentRead).checked

private def universeResult {T : Context.{u}} :
    Map (TypeForm.universeType (Γ := T)).formed.total russellUniverse.{u} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

/-- Opening the installed curried graph at its generic external
    argument recovers the actual chosen universe classifier. -/
theorem generic_reads (X : (lowered site typeRead).next.models.Obj) :
    (applyGraph (lowered site typeRead).opening X.old (freshGraph (lowered site typeRead) X)).value.thenMap universeResult =
      X.family.classify :=
  (congrArg (fun graph => graph.value.thenMap (universeResult (T := (scope.underExternal domain).total)))
    (application_reads_terminal (lowered site typeRead) X)).trans rfl

private def evaluated (X : (lowered site typeRead).next.models.Obj) :
    Graph .universeType (((earlier (lowered site typeRead)).externalBinder domain).chart X) :=
  universeGraph _ X.family.classify

private theorem chart_exact (X : (lowered site typeRead).next.models.Obj) :
    ((bind (lowered site typeRead)).chart X) =
      (bindExternal (earlier (lowered site typeRead)) domain .universeType (evaluated site typeRead)).chart X :=
  rfl

private abbrev selectedArgument (argument : Argument domain) :=
  externalArgument (fresh (scope := scope) (domain := domain)).parameter (domain.reindex scope.parameters)
    (aligns ▸ ExternalTheory.pullArgument (boundScope (scope := scope) (domain := domain)).parameters argument)

private theorem selectedArgument_over (argument : Argument domain) :
    SignatureLargeApplication.Over (domain.reindex scope.parameters).family.projection
      (fresh (scope := scope) (domain := domain)).parameter (selectedArgument argument) :=
  externalArgument_at _ _ _

private theorem argument_fits (argument : Argument domain) (X : (lowered site typeRead).next.models.Obj) :
    (((bind (lowered site typeRead)).chart X).thenMap (selectedArgument (scope := scope) argument).name).thenMap
      (domain.reindex scope.parameters).family.projection = site.chart X.old :=
  (Map.equal_of_apply_eq fun point =>
    selectedArgument_over (scope := scope) argument (((bind (lowered site typeRead)).chart X).apply point)).trans
      (SignatureNativeMixedHeadInstallation.bind_reads_earlier (lowered site typeRead) X)

/-- The argument actually supplied by the host yields a map into the
    original opened external arity of the installed universe leaf. -/
def argumentMap (argument : Argument domain) (X : (lowered site typeRead).next.models.Obj) :
    Map ((bind (lowered site typeRead)).input.space X) ((opened site (domain := domain)).input.space X.old) :=
  (openArgument (domain.reindex scope.parameters).family.projection (site.chart X.old) (Map.identityMap _)
    (((bind (lowered site typeRead)).chart X).thenMap (selectedArgument (scope := scope) argument).name)
    (argument_fits site typeRead argument X)).thenMap (externalOpen site domain X.old).backward

/-- The original checker output under the actual installed binder is the
    chosen new universe read at the host-selected external argument. -/
theorem application_classifier (X : (lowered site typeRead).next.models.Obj) :
    ((bind (lowered site typeRead)).chart X).thenMap (selection argumentRead).code.name =
      (argumentMap site typeRead argument X).thenMap X.family.classify := by
  have calculation := fresh_external_beta (earlier (lowered site typeRead)) domain .universeType
    (evaluated site typeRead) X (selectedArgument (scope := scope) argument) (selectedArgument_over (scope := scope) argument)
  have result := congrArg (fun name =>
    name.thenMap (universeResult (T := (scope.underExternal domain).total))) calculation
  exact result

private abbrev U := (opened site (domain := domain)).input

private def oldSite : Site (lowered site typeRead).next.paths scope where
  input := weaken (U site (domain := domain)) site.input
  generated := weakenGenerated (U site (domain := domain)) site.generated
  parameter := weakenMap (U site (domain := domain)) site.parameter
  chart X := site.chart X.old
  over X := site.over X.old

private theorem path_identity {shape : SignatureNativePrefixExpressions.Shape P.paths}
    {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (shape.change (P.models.thenDo (P.models.id (P.paths f).apex) (P.models.id (P.paths f).apex))).thenMap (shape.motion f) =
      shape.motion f := by
  rw [P.models.id_then, shape.change_id]
  rfl

private def oldArity : Morphism (bind (lowered site typeRead)).input (oldSite site typeRead).input where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves f := by
    exact (path_identity (shape := site.input) f.old).symm

/-- Read the actual external argument in the original terminal arity,
    preserving all of the path data of the installed prefix. -/
def argumentArity (argument : Argument domain) :
    Morphism (bind (lowered site typeRead)).input (weaken (U site (domain := domain)) (U site (domain := domain))) :=
  (oldArity site typeRead).thenMap (Substitution.externalArgument (oldSite site typeRead) argument)

private theorem sigmaPayload {A : Type v} {F : A → Type w} {left right : Sigma F} (same : left = right) :
    HEq left.2 right.2 := by
  cases same
  rfl

private theorem castPayload {X : Context.{u}} {first last : Fibrant.{u+1,u} X}
    (same : first = last) (argument : Argument first) {d : Nat} (value : X.At d) :
    HEq ((show Argument last from same ▸ argument).term.name.apply value).2
      (argument.term.name.apply value).2 := by
  cases same
  rfl

private theorem selectedArgument_name (argument : Argument domain) :
    (selectedArgument (scope := scope) argument).name =
      (fresh (scope := scope) (domain := domain)).parameter.thenMap
        (ExternalTheory.pullArgument scope.parameters argument).term.name := by
  let change := (fresh (scope := scope) (domain := domain)).parameter
  let current := (boundScope (scope := scope) (domain := domain)).parameters
  let first := ExternalTheory.pullArgument scope.parameters argument
  let last := ExternalTheory.pullArgument current argument
  let transported : Argument ((domain.reindex scope.parameters).reindex change) := aligns ▸ last
  apply Map.equal_of_apply_eq
  intro d entry
  have bottom : change.apply (transported.term.name.apply entry).1 = (first.term.name.apply (change.apply entry)).1 :=
    (congrArg change.apply (transported.over entry)).trans (first.over (change.apply entry)).symm
  have before := sigmaPayload (congrArg (fun map => map.apply (change.apply entry))
    (ExternalTheory.pulledArgument_over scope.parameters argument))
  have after := sigmaPayload (congrArg (fun map => map.apply entry)
    (ExternalTheory.pulledArgument_over current argument))
  exact Sigma.ext bottom ((castPayload aligns last entry).trans (after.trans before.symm))

private theorem argumentMap_prior (argument : Argument domain) (X : (lowered site typeRead).next.models.Obj) :
    (argumentMap site typeRead argument X).thenMap
      ((SignatureNativePrefixExternalBindings.oldInput site.parameter domain).map X.old) = Map.identityMap _ := by
  let opening := externalOpen site domain X.old
  let original := (SignatureNativePrefixExternalBindings.oldInput site.parameter domain).map X.old
  let lexicalOld := oldInput (domain.reindex scope.parameters).family.projection (site.chart X.old)
  have onto : opening.backward.thenMap original = lexicalOld := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map => map.apply (opening.backward.apply point)) (externalOpen_parameter site domain X.old)).symm.trans
      (congrArg lexicalOld.apply (opening.forward_backward point))
  have comparison := congrArg (openArgument (domain.reindex scope.parameters).family.projection (site.chart X.old)
    (Map.identityMap _) (((bind (lowered site typeRead)).chart X).thenMap (selectedArgument (scope := scope) argument).name)
    (argument_fits site typeRead argument X)).thenMap onto
  exact comparison

private theorem argumentMap_chart (argument : Argument domain) (X : (lowered site typeRead).next.models.Obj) :
    (argumentMap site typeRead argument X).thenMap ((opened site (domain := domain)).chart X.old) =
      (site.chart X.old).thenMap (ExternalTheory.pullArgument scope.parameters argument).term.name := by
  let opening := externalOpen site domain X.old
  let lexicalArg := actualArgument (domain.reindex scope.parameters).family.projection (site.chart X.old)
  have onto : opening.backward.thenMap ((opened site (domain := domain)).chart X.old) = lexicalArg := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun map => map.apply (opening.backward.apply point)) (externalOpen_argument site domain X.old)).symm.trans
      (congrArg lexicalArg.apply (opening.forward_backward point))
  have comparison := congrArg (openArgument (domain.reindex scope.parameters).family.projection (site.chart X.old)
    (Map.identityMap _) (((bind (lowered site typeRead)).chart X).thenMap (selectedArgument (scope := scope) argument).name)
    (argument_fits site typeRead argument X)).thenMap onto
  exact comparison.trans
    ((congrArg ((bind (lowered site typeRead)).chart X).thenMap (selectedArgument_name argument)).trans
      (congrArg (fun base => base.thenMap (ExternalTheory.pullArgument scope.parameters argument).term.name)
        (SignatureNativeMixedHeadInstallation.bind_reads_earlier (lowered site typeRead) X)))

theorem argumentArity_reads (argument : Argument domain) (X : (lowered site typeRead).next.models.Obj) :
    (argumentArity site typeRead argument).map X = argumentMap site typeRead argument X := by
  let actual := argumentMap site typeRead argument X
  let sub := Substitution.external (oldSite site typeRead) argument
  have first := (Substitution.externalArgument_prior (oldSite site typeRead) argument X).trans
    (argumentMap_prior site typeRead argument X).symm
  have second := (sub.chart X).symm.trans (argumentMap_chart site typeRead argument X).symm
  have named := congrArg (fun (move : Map ((oldSite site typeRead).input.space X) (scope.underExternal domain).total) =>
    move.thenMap (scope.underExternal domain).parameters) second
  have leftRead := congrArg (sub.arity.map X).thenMap (((oldSite site typeRead).externalBinder domain).over X)
  have rightRead := congrArg actual.thenMap ((opened site (domain := domain)).over X.old)
  have payload := leftRead.symm.trans (named.trans rightRead)
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  exact Prod.ext (congrArg (fun move => move.apply point) first) (congrArg (fun move => move.apply point) payload)

private abbrev universeRead :
    Read (P := P.adjoinUniverse (U site (domain := domain))) host
      (freshSite (opened site (domain := domain))) (.variable 0) :=
  ⟨.fresh _, PUnit.unit⟩

private abbrev familyAtArgument (argument : Argument domain) :=
  reindex (universeRead (host := host) site (domain := domain)).tree.evaluate.endpoint (argumentArity site typeRead argument)

private theorem universeFamily (X : (lowered site typeRead).next.models.Obj) :
    (universeRead (host := host) site (domain := domain)).tree.evaluate.endpoint.family X = X.family :=
  congrArg (fun (entry : SignatureNativePrefixCodeLineModels.Endpoint (weaken (U site (domain := domain))
    (U site (domain := domain)))) => entry.family X)
    (freshUniverse_endpoint host (opened site (domain := domain)))

private theorem resultNames (X : (lowered site typeRead).next.models.Obj) :
    ((familyAtArgument site typeRead argument).family X).classify =
      ((bind (lowered site typeRead)).chart X).thenMap (selection argumentRead).code.name := by
  let arity := argumentArity site typeRead argument
  exact (classify_reindex _ (arity.map X)).trans
    ((congrArg (arity.map X).thenMap (congrArg Fibrant.classify (universeFamily site typeRead X))).trans
      ((congrArg (fun move => move.thenMap X.family.classify) (argumentArity_reads site typeRead argument X)).trans
        (application_classifier site typeRead argumentRead X).symm))

private def meaning : Meaning host (bind (lowered site typeRead)) (.externalApply (.variable 0) argumentToken) :=
  ⟨(selection argumentRead).code, application_checks argumentRead,
    Action.ofEndpoint (bind (lowered site typeRead)) (familyAtArgument site typeRead argument)
      (resultNames site typeRead argumentRead)⟩

/-- Compile the actual fresh external application by pulling the whole
    selected terminal universe back along the actual argument. -/
def interpret : Read host (bind (lowered site typeRead)) (.externalApply (.variable 0) argumentToken) :=
  let root := universeRead (host := host) site (domain := domain)
  let chosen := argumentArity site typeRead argument
  let exactEndpoint : (meaning site typeRead argumentRead).endpoint = familyAtArgument site typeRead argument :=
    Action.ofEndpoint_exact (bind (lowered site typeRead)) (familyAtArgument site typeRead argument)
    (resultNames site typeRead argumentRead)
  Read.known (meaning site typeRead argumentRead) (exactEndpoint.symm ▸
    reindexMotions root.tree.evaluate.endpoint chosen (root.tree.motions root.leaves))

theorem interpret_endpoint :
    (interpret site typeRead argumentRead).tree.evaluate.endpoint = familyAtArgument site typeRead argument :=
  Action.ofEndpoint_exact (bind (lowered site typeRead)) (familyAtArgument site typeRead argument)
    (resultNames site typeRead argumentRead)

/-- The selected decoder inherits the terminal universe's naming,
    matching pullback support and terminal unit fibre through the
    actual external argument, including all of its motions. -/
def certificate :
    Certificate (P := (lowered site typeRead).next) (interpret site typeRead argumentRead).tree.evaluate.endpoint
      ((interpret site typeRead argumentRead).tree.motions (interpret site typeRead argumentRead).leaves) :=
  ((SignatureNativePrefixDecodedDeclarationCertificates.fresh host (opened site (domain := domain))).reindex
    (argumentArity site typeRead argument)
    ((lowered site typeRead).next.generated_supported (bind (lowered site typeRead)).generated)
    ((lowered site typeRead).next.generated_supported (freshSite (opened site (domain := domain))).generated)).changeEndpoint
      (interpret_endpoint site typeRead argumentRead).symm

private def readAt (token : Nat) (picked : {value // host.external.term scope.base token = some value}) :
    Option (Read host (bind (lowered site typeRead)) (.externalApply (.variable 0) token)) := by
  classical
  rcases picked with ⟨⟨found, argument⟩, accepted⟩
  exact if same : found = domain then by
    cases same
    exact some (interpret site typeRead accepted)
  else none

/-- Read slot zero of this installed product and the original external
    argument token. The selected terminal body comes from the declaration. -/
def read (token : Nat) :
    Option (Read host (head site typeRead).bound (.externalApply (.variable 0) token)) :=
  (host.external.term scope.base token).attach.bind (readAt site typeRead token)

theorem read_replays : read site typeRead argumentToken = some (interpret site typeRead argumentRead) := by
  classical
  change ((host.external.term scope.base argumentToken).attach.bind (readAt site typeRead argumentToken)) = _
  rw [Option.attach_eq_some _ ⟨⟨domain, argument⟩, argumentRead⟩]
  change readAt site typeRead argumentToken ⟨⟨domain, argument⟩, argumentRead⟩ = _
  simp [readAt]

/-- Every normal lowering of this declaration selects the same
    universe leaf, independently of the other compiler queries. -/
theorem compile_installs (queries : Queries host P) :
    compile queries site (.externalProduct typeToken .typeUniverse) = some (checked site typeRead) :=
  compile_replays queries (.external typeRead (.universeType (scope.underExternal domain))) rfl

/-- The ordinary raw tape installs this exact head at the current state. -/
theorem readHead_exact (resolver : SignatureNativeRawTapeCompiler.Resolver B host)
    (state : resolver.State site) :
    SignatureNativeRawTapeCompiler.readHead resolver state (.externalProduct typeToken .typeUniverse) =
      some (head site typeRead) := by
  exact SignatureNativeRawTapeCompiler.readHead_externalLowered resolver state (compile_installs site typeRead _)

private def readChecked {written : RawType} (installed : Checked (host := host) site written) (token : Nat) :
    Option (Read host (Head.lowered installed).bound (.externalApply (.variable 0) token)) := by
  rcases installed with ⟨formed, recipe, lowered⟩
  cases recipe with
  | external lookup tail =>
    cases tail with
    | universeType =>
      classical
      exact if same : lowered = SignatureNativeFreshExternalUniverse.lowered site lookup then by
        cases same
        exact read site lookup token
      else none
    | decoded | identity | positive | external => exact none
  | universeType | decoded | identity | positive => exact none

/-- Recover the fresh-function read directly from the actually installed
    head. Only the external token is read at use time. -/
def readInstalled {written : RawType} (installed : Head host site written) (token : Nat) :
    Option (Read host installed.bound (.externalApply (.variable 0) token)) :=
  match installed with
  | .lowered checked => readChecked site checked token
  | _ => none

theorem readInstalled_replays :
    readInstalled site (head site typeRead) argumentToken = some (interpret site typeRead argumentRead) := by
  simpa [readInstalled, readChecked, checked] using read_replays site typeRead argumentRead

theorem read_certifies {token : Nat}
    {returned : Read host (head site typeRead).bound (.externalApply (.variable 0) token)}
    (accepted : read site typeRead token = some returned) :
    Nonempty (Certificate (P := (head site typeRead).next) returned.tree.evaluate.endpoint
      (returned.tree.motions returned.leaves)) := by
  classical
  obtain ⟨⟨⟨chosen, supplied⟩, selected⟩, _, found⟩ := Option.bind_eq_some_iff.mp accepted
  by_cases aligned : chosen = domain
  · cases aligned
    have exactly : interpret site typeRead selected = returned := by
      apply Option.some.inj
      simp [readAt] at found
      exact found
    cases exactly
    exact ⟨certificate site typeRead selected⟩
  · simp [readAt, aligned] at found

/-- Any output of the actual installed-head reader carries the full
    declaration certificate, with no additional matching or naming query. -/
theorem readInstalled_certifies {written : RawType} (installed : Head host site written) {token : Nat}
    {returned : Read host installed.bound (.externalApply (.variable 0) token)}
    (accepted : readInstalled site installed token = some returned) :
    Nonempty (Certificate (P := installed.next) returned.tree.evaluate.endpoint
      (returned.tree.motions returned.leaves)) := by
  classical
  cases installed with
  | lowered value =>
    rcases value with ⟨formed, recipe, selected⟩
    cases recipe with
    | external lookup tail =>
      cases tail with
      | universeType =>
        by_cases same : selected = lowered site lookup
        · cases same
          simp [readInstalled, readChecked] at accepted
          exact read_certifies site lookup accepted
        · simp [readInstalled, readChecked, same] at accepted
      | decoded | identity | positive | external => simp [readInstalled, readChecked] at accepted
    | universeType | decoded | identity | positive => simp [readInstalled, readChecked] at accepted
  | «universe» | represented | resolvedEndpoint | codeLine | namedCodeLine | resolvedCodeLine => cases accepted

end
end NatCubical.Glue.Sections.SignatureNativeFreshExternalUniverse
