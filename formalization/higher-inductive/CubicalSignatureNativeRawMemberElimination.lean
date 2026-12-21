import CubicalSignatureNativePrefixNativeResolvedCall

namespace NatCubical.Glue.Sections.SignatureNativeRawMemberElimination

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead readBased readJ)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixTermExpressions (Member nativeObservation)
open SignatureNativePrefixBasedMotiveSite (arity binder opened refl)
open SignatureNativePrefixMemberJSource (Computation)
open SignatureNativePrefixResolvedMemberJCall (accepted center RepresentedProof)
open SignatureNativePrefixExpressions (Morphism totals)
open SignatureNativeDependentSortDisplays (classify)
open SignatureBasedSourceReindex (betaBoundary_value kernelMember kernel_output memberCoordinates universeRead)
open SignatureNativePrefixArityLimits (pathShape pathMorphism endpointMorphism constantMorphism)
open SignatureNativePrefixResolvedMethodMotions (actual interpreted nativeMotion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths paths)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {domain point motive method endpoint proof : RawTerm}

/-- Reuse the actual host conversion for the written point and check that
    its represented index is the written domain's interpretation. -/
def readStart (type : CodeRead host site domain) (source : Member host site point) :
    Option (Endpoint type point) := by
  classical
  exact (host.atMember type.code source.lexical).attach.bind fun selected =>
    if typed : source.index = type.index then
      some (source.endpoint type selected.property (fun X => congrArg (fun map => map.map X) typed))
    else none

theorem readStart_replays (type : CodeRead host site domain) (source : Member host site point)
    {value} (selected : host.atMember type.code source.lexical = some value)
    (typed : source.index = type.index) :
    readStart type source = some
      (source.endpoint type selected (fun X => congrArg (fun map => map.map X) typed)) := by
  classical
  unfold readStart
  rw [show (host.atMember type.code source.lexical).attach = some ⟨value, selected⟩ from by
    apply Option.attach_eq_some_iff.mpr
    exact selected]
  simp [typed]

variable (type : CodeRead host site domain) (start : Endpoint type point)

/-- Match the recursive semantic reads to the body and method selected
    by the original native based checker. -/
structure AtMotive where
  code : CodeRead host (opened type start) motive
  method : Member host site method
  typed : method.index = (refl type start).thenMap code.index

def readMotive (code : CodeRead host (opened type start) motive) (sourceMethod : Member host site method) :
    Option (AtMotive (motive := motive) (method := method) type start) := by
  classical
  exact if typed : sourceMethod.index = (refl type start).thenMap code.index then
    some ⟨code, sourceMethod, typed⟩ else none

theorem AtMotive.names {type : CodeRead host site domain} {start : Endpoint type point}
    (meaning : AtMotive (motive := motive) (method := method) type start) (chosen : BasedRead host scope (binder type start) motive method) (X : P.models.Obj) :
    ((opened type start).chart X).thenMap chosen.code.name =
      (meaning.code.index.map X).thenMap (classify (P.carrier.obj X)) := by
  rw [Option.some.inj (chosen.codeAt.symm.trans meaning.code.checked)]
  exact meaning.code.agrees X

variable (meaning : AtMotive (motive := motive) (method := method) type start)

/-- The proof operand is checked against the whole path actually selected
    by the native kernel, including its start and constant fibre index. -/
def readProof (call : JRead host scope (center type start).start motive method endpoint proof)
    (native : Morphism site.input (pathShape (totals P.paths))) : Option (RepresentedProof type start call) := by
  classical
  exact if selected :
      native.thenMap (endpointMorphism (totals P.paths) false) = start.value ∧
      native.thenMap (pathMorphism (SignatureNativePrefixExpressions.projection P.paths)) =
        type.index.thenMap (constantMorphism (SignatureNativePrefixExpressions.indices P.paths)) ∧
      ∀ (X : P.models.Obj) (d : Nat) (sample : (site.input.space X).At d),
        (nativeObservation (P := P) X).apply ((native.map X).apply sample) =
          (universeRead type.code.name).apply
            (((accepted type start call).selected.arguments.identity.apply ((site.chart X).apply sample)).path)
    then some ⟨native, selected.1, selected.2.1, fun X {_} sample => selected.2.2 X _ sample⟩
    else none

theorem readMotive_replays (prepared : AtMotive (motive := motive) (method := method) type start) :
    readMotive type start prepared.code prepared.method = some prepared := by
  classical
  simp [readMotive, prepared.typed]

theorem readProof_replays (call : JRead host scope (center type start).start motive method endpoint proof)
    (argument : RepresentedProof type start call) :
    readProof type start call argument.native = some argument := by
  classical
  simp [readProof, argument.lower, argument.index, fun X d sample => @argument.reads X d sample]

namespace Eliminate

open SignatureNativePrefixNativeResolvedCall (chosen chosen_at nativeValue selected_native_observation)

variable (call : JRead host scope (center type start).start motive method endpoint proof)
  (argument : RepresentedProof type start call)

/-- Per-model output at the original chosen lift, before requiring
    strict compatibility with maps between models. -/
def result (X : P.models.Obj) : Map (site.input.space X) ((totals P.paths).space X) :=
  (chosen_at type start call meaning.code.index (meaning.names (chosen type start call))
    meaning.method meaning.typed argument X).thenMap
  ((nativeValue type start call meaning.code.index (meaning.names (chosen type start call))
    meaning.method meaning.typed).map X)

theorem result_reads (X : P.models.Obj) :
    (memberCoordinates call.result.output).map (site.chart X).thenMap =
      some ((result type start meaning call argument X).thenMap (nativeObservation X)) :=
  selected_native_observation type start call meaning.code.index
    (meaning.names (chosen type start call)) meaning.method meaning.typed argument X

/-- The exact strict laws needed of the chosen *result* to place it in
    the native term grammar. -/
structure ResultLaws : Prop where
  natural : ∀ {X Y} (f : P.models.Hom X Y),
    (result type start meaning call argument X).thenMap ((totals P.paths).change f) =
      (site.input.change f).thenMap (result type start meaning call argument Y)
  preserves : ∀ {X Y} (f : P.models.Hom X Y),
    (result type start meaning call argument (P.paths f).apex).thenMap ((totals P.paths).motion f) =
      (site.input.motion f).thenMap (applyPaths (result type start meaning call argument Y))

def compile (laws : ResultLaws type start meaning call argument) :
    Member host site (.memberJ domain point motive method endpoint proof) where
  lexical := (accepted type start call).output
  checked := (accepted type start call).checks
  code := call.premises.data.atArguments call.result.arguments.identity
  member := kernelMember call.result
  erased := kernel_output call.result |> congrArg some
  native := ⟨result type start meaning call argument, laws.natural, laws.preserves⟩
  reads X := by
    have found := result_reads type start meaning call argument X
    rw [kernel_output] at found
    exact Option.some.inj found

def finish : Option (Member host site (.memberJ domain point motive method endpoint proof)) := by
  classical
  exact if laws : ResultLaws type start meaning call argument then
    some (compile type start meaning call argument laws) else none

theorem finish_replays (laws : ResultLaws type start meaning call argument) :
    finish type start meaning call argument = some (compile type start meaning call argument laws) := by
  classical
  simp [finish, laws]

end Eliminate

variable (body : ∀ start : Endpoint type point, Option (CodeRead host (opened type start) motive))

/-- Run the native reader at the represented center, then check the
    selected whole proof and strict motion of the resulting member. -/
def elaborateJ (source : Member host site point) (sourceMethod : Member host site method)
    (path : Morphism site.input (pathShape (totals P.paths))) :
    Option (Member host site (.memberJ domain point motive method endpoint proof)) :=
  (readStart type source).bind fun start =>
    (readJ host scope (center type start).start motive method endpoint proof).bind fun call =>
      (body start).bind fun motiveCode =>
        (readMotive type start motiveCode sourceMethod).bind fun prepared =>
          (readProof type start call path).bind fun argument =>
            Eliminate.finish type start prepared call argument

theorem elaborateJ_replays (source : Member host site point)
    {start : Endpoint type point} (startRead : readStart type source = some start)
    (call : JRead host scope (center type start).start motive method endpoint proof)
    (prepared : AtMotive (motive := motive) (method := method) type start)
    (bodyRead : body start = some prepared.code)
    (argument : RepresentedProof type start call)
    (laws : Eliminate.ResultLaws type start prepared call argument) :
    elaborateJ type body source prepared.method argument.native =
      some (Eliminate.compile type start prepared call argument laws) := by
  simp only [elaborateJ, startRead, Option.bind_some, call.replay, bodyRead, readMotive_replays,
    readProof_replays, Eliminate.finish_replays type start prepared call argument laws]

/-- The original beta checker selects a computation in the same opened
    motive as elimination. A represented method and motive determine
    the motion of its whole canonical computation line. -/
structure Beta where
  start : Endpoint type point
  lexical : BasedRead host scope (binder type start) motive method
  prepared : AtMotive (motive := motive) (method := method) type start

def readBeta (source : Member host site point) (sourceMethod : Member host site method) :
    Option (Beta (point := point) (motive := motive) (method := method) type) :=
  (readStart type source).bind fun start =>
    (readBased host scope (binder type start) motive method).bind fun checked =>
      (body start).bind fun motiveCode =>
        (readMotive type start motiveCode sourceMethod).map fun prepared =>
          ⟨start, checked, prepared⟩

namespace Beta

open SignatureNativePrefixResolvedMemberJ (motiveTotal selectedAt selected_beta wholeFiller)

variable {type} (found : Beta (point := point) (motive := motive) (method := method) type)

def computation : Computation host scope domain point motive method :=
  ⟨center type found.start, found.lexical⟩

theorem checks :
    RawTerm.elaborate host scope (.memberBeta domain point motive method) = some found.computation.output :=
  found.computation.checks

abbrev display := actual type found.start found.lexical found.prepared.code.index (found.prepared.names found.lexical)
abbrev interpretation := interpreted type found.start found.lexical found.prepared.code.index (found.prepared.names found.lexical)
abbrev motion := found.display.motion
abbrev laws := nativeMotion type found.start found.lexical found.prepared.code.index found.prepared.method
  found.prepared.typed (found.prepared.names found.lexical)

private def forward (X : P.models.Obj) :
    Map (site.input.space X) (paths ((motiveTotal type found.start found.interpretation found.motion).space X)) :=
  (((refl type found.start).map X).thenMap
    (selectedAt type found.start found.lexical found.interpretation found.motion X found.laws)).thenMap
      ((wholeFiller type found.start found.lexical found.interpretation found.motion found.laws).map X)

/-- The native reversed filler is a map of cubical presheaves at every
    model, with its argument restricted along the original reflexivity. -/
def lineAt (X : P.models.Obj) :
    Map (site.input.space X) (paths ((motiveTotal type found.start found.interpretation found.motion).space X)) where
  apply {d} point := ((motiveTotal type found.start found.interpretation found.motion).space X).restrict
    ((found.forward X).apply point) (reverseLineSub d)
  natural {d e} point sub := by
    let total := (motiveTotal type found.start found.interpretation found.motion).space X
    let first : total.At (d+1) := (found.forward X).apply point
    let next : total.At (e+1) := (found.forward X).apply ((site.input.space X).restrict point sub)
    have exactRead : total.restrict first sub.lift = next := (found.forward X).natural point sub
    exact (restrict_reverseLine_lift total first sub).trans
      (congrArg (fun value => total.restrict value (reverseLineSub e)) exactRead)

abbrev valueAt (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :=
  (found.lineAt X).apply point

theorem valueAt_reads (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (SignatureNativePrefixResolvedMemberJ.readMotive type found.start found.lexical found.interpretation X).value.apply (found.valueAt X point) =
      found.computation.line.value ((site.chart X).apply point) :=
  (selected_beta type found.start found.lexical found.interpretation found.motion X found.laws point).trans
    (betaBoundary_value found.lexical.data found.lexical.body found.lexical.converted
      ((site.chart X).apply point)).symm

/-- Both signed faces of the native line read the faces of the actual
    written computation. -/
theorem valueAt_face (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) (side : Bool) :
    (SignatureNativePrefixResolvedMemberJ.readMotive type found.start found.lexical found.interpretation X).value.apply
      (((motiveTotal type found.start found.interpretation found.motion).space X).restrict
        (found.valueAt X point) (CubeSub.close side)) =
      (found.computation.line.endpoint side).apply ((site.chart X).apply point) := by
  let read := (SignatureNativePrefixResolvedMemberJ.readMotive type found.start found.lexical found.interpretation X).value
  have restrictRead := (read.natural (found.valueAt X point) (CubeSub.close side)).symm
  exact restrictRead.trans ((congrArg (fun value => found.lexical.data.family.family.total.restrict value (CubeSub.close side))
    (found.valueAt_reads X point)).trans (found.computation.line.end_at ((site.chart X).apply point) side))

end Beta

theorem readBeta_replays {source : Member host site point}
    (found : Beta (point := point) (motive := motive) (method := method) type)
    (startRead : readStart type source = some found.start)
    (bodyRead : body found.start = some found.prepared.code) :
    readBeta type body source found.prepared.method = some found := by
  simp only [readBeta, startRead, Option.bind_some, found.lexical.replay, bodyRead, readMotive_replays,
    Option.map_some]

end
end NatCubical.Glue.Sections.SignatureNativeRawMemberElimination
