import CubicalSignatureNativeAnchoredJCoverDescent
import CubicalSignatureNativePrefixRawCodeElimination
import CubicalSignatureNativeInstalledCodePathSpines

namespace NatCubical.Glue.Sections.SignatureNativeAnchoredJCheckedRequests

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Binder Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeInstalledCodePathSpines (LexicalPath lexicalPath lexicalPath_replays)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureNativeAnchoredJCoverDescent (Requests capUpper cap trace pair Overlap overlap_iff)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureNativePrefixArityLimits (left right square)
open SignatureNativePrefixRawCodeElimination (FixedChart)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized)
open SignatureNativeResolvedCodeIdentityAnchoredJ (result result_cap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint)
open GuardedCarrierReflection

universe u

noncomputable section

structure Written where
  start : RawTerm
  motive : RawTerm
  method : RawTerm
  reached : RawTerm
  proof : RawTerm
  follow : RawTerm

/-- The upper comparison is a second written code proof. The host checks its lower code against the result endpoint. -/
structure Checked (host : Host.{u}) (scope : Scope.{u}) (written : Written) where
  call : Elimination host scope written.start written.motive written.method written.reached written.proof
  next : LexicalPath host scope written.follow
  connects : SignatureSurface.Host.RealizedConversion (next.line.endpoint false) call.selected.reached.name
  accepted : host.identity.conversion (next.line.endpoint false) call.selected.reached.name = some connects

def read (host : Host.{u}) (scope : Scope.{u}) (written : Written) : Option (Checked host scope written) := do
  let call ← readCodeJ host scope written.start written.motive written.method written.reached written.proof
  let next ← lexicalPath host scope written.follow
  let connect ← (host.identity.conversion (next.line.endpoint false) call.selected.reached.name).attach
  return ⟨call, next, connect.val, connect.property⟩

variable {host : Host.{u}} {scope : Scope.{u}} {written : Written} (found : Checked host scope written)

theorem read_replays : read host scope written = some found := by
  simp only [read, found.call.replays, lexicalPath_replays found.next, Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨found.connects, found.accepted⟩]
  rfl

theorem read_complete (call : Elimination host scope written.start written.motive written.method written.reached written.proof)
    (next : LexicalPath host scope written.follow) (converts : host.identity.converts (next.line.endpoint false) call.selected.reached.name) :
    (read host scope written).isSome := by
  obtain ⟨connects, accepted⟩ := (host.identity.conversion_exists _ _).mpr converts
  exact Option.isSome_iff_exists.mpr ⟨⟨call, next, connects, accepted⟩, read_replays _⟩

def upperTrace : Map scope.total (paths russellUniverse.{u}) := ⟨found.next.line.value, found.next.line.natural⟩

theorem follow_starts : (upperTrace found).thenMap (endpoint russellUniverse.{u} false) =
    found.call.selected.arguments.identity.thenMap (capUpper found.call.first.name) := by
  apply Map.equal_of_apply_eq
  intro d point
  refine (found.next.line.end_at point false).trans ((congrArg (fun name => name.apply point) found.connects.equal).trans ?_)
  have atFace := found.call.selected.line.end_at point true
  have retag := found.call.selected.arguments_whole point
  change found.call.selected.reached.name.apply point =
    russellUniverse.restrict (found.call.selected.arguments.identity.apply point).path.2 (BoundSides.CubeSub.close true)
  exact ((congrArg (fun name => name.apply point) found.call.selected.right_face).symm.trans atFace.symm).trans
    (congrArg (fun cube => russellUniverse.restrict cube (BoundSides.CubeSub.close true)) retag.symm)

/-- The original checker fixes both the whole cap and the whole upper comparison after conversion. -/
def argument : Map scope.total (Requests found.call.first.name) where
  apply point := ⟨(found.call.selected.arguments.identity.apply point, (upperTrace found).apply point),
    congrArg (fun m => m.apply point) (follow_starts found)⟩
  natural point sub := Subtype.ext (Prod.ext (found.call.selected.arguments.identity.natural point sub)
    ((upperTrace found).natural point sub))

theorem argument_cap : (argument found).thenMap (cap found.call.first.name) = found.call.selected.arguments.identity := rfl

theorem argument_trace : (argument found).thenMap (trace found.call.first.name) = upperTrace found := rfl

/-- At the original face the checked request reads the exact kernel argument and its full J member. -/
theorem original_result : (argument found).thenMap
    ((result (SignatureNativeAnchoredJCoverDescent.old found.call.first.name) (cap found.call.first.name) rfl
      (SignatureNativeAnchoredJCoverDescent.upper found.call.first.name)
      (SignatureNativeAnchoredJCoverDescent.cap_reads found.call.first.name) found.call.fixed.premises.data).atEnd false).value =
      found.call.fixed.premises.data.elimination found.call.selected.arguments :=
  congrArg (argument found).thenMap (result_cap (SignatureNativeAnchoredJCoverDescent.old found.call.first.name)
    (cap found.call.first.name) rfl (SignatureNativeAnchoredJCoverDescent.upper found.call.first.name)
    (SignatureNativeAnchoredJCoverDescent.cap_reads found.call.first.name) found.call.fixed.premises.data)

section Covered

variable {B : Context.{u}} {P : Prefix B} {site : Site P.paths scope} (cover : Resolution site.input)

/-- The local native chart supplies exact reads of the original lexical variables on every point of the cover. -/
structure CoveredChart where
  lexical : Morphism cover.arity (external P.paths scope.total)
  reads : ∀ X, lexical.map X = (cover.toArgument.map X).thenMap (site.chart X)

def pullFixed (chart : FixedChart site) : CoveredChart cover :=
  ⟨cover.toArgument.thenMap chart.lexical, fun X => congrArg (cover.toArgument.map X).thenMap (chart.names X)⟩

variable (chart : CoveredChart cover)

def localCap : Morphism cover.arity (external P.paths (Binder.codes found.call.first.name).scope) :=
  chart.lexical.thenMap (externalMap found.call.selected.arguments.identity)

def localTrace : Morphism cover.arity (external P.paths (paths russellUniverse.{u})) :=
  chart.lexical.thenMap (externalMap (upperTrace found))

theorem localStarts : (localTrace found cover chart).thenMap (externalMap (endpoint russellUniverse.{u} false)) =
    (localCap found cover chart).thenMap (externalMap (capUpper found.call.first.name)) :=
  Morphism.ext (funext fun X => congrArg (chart.lexical.map X).thenMap (follow_starts found))

private theorem lexical_constant (X : P.models.Obj) {d : Nat} {a b : (cover.arity.space X).At d}
    (same : (cover.toArgument.map X).apply a = (cover.toArgument.map X).apply b) :
    (chart.lexical.map X).apply a = (chart.lexical.map X).apply b := by
  rw [chart.reads X]
  exact congrArg (site.chart X).apply same

/-- The cover overlap law follows from checking the same original cap, with all of its proof coordinate. -/
theorem cap_overlap : Overlap cover (localCap found cover chart) :=
  (overlap_iff cover _).mpr fun X _ _ _ same => congrArg found.call.selected.arguments.identity.apply
    (lexical_constant cover chart X same)

/-- The same literal trace is read on the two overlap charts, including its generic clock. -/
theorem trace_overlap : Overlap cover (localTrace found cover chart) :=
  (overlap_iff cover _).mpr fun X _ _ _ same => congrArg (upperTrace found).apply (lexical_constant cover chart X same)

def descended : Morphism site.input (external P.paths (Requests found.call.first.name)) :=
  SignatureNativeAnchoredJCoverDescent.request found.call.first.name cover (localCap found cover chart)
    (localTrace found cover chart) (localStarts found cover chart)
    (cap_overlap found cover chart) (trace_overlap found cover chart)

theorem descended_reads (X : P.models.Obj) : (descended found cover chart).map X =
    (site.chart X).thenMap (argument found) := by
  let localRead := pair found.call.first.name (localCap found cover chart) (localTrace found cover chart) (localStarts found cover chart)
  have factor : cover.toArgument.thenMap (descended found cover chart) = localRead :=
    SignatureNativeAnchoredJCoverDescent.request_replays _ _ _ _ _ _ _
  apply Map.equal_of_apply_eq
  intro d p
  let choice := (cover.uniform X).contractedFibres
  have key := congrArg (fun map => (map.map X).apply (choice.centre.apply p)) factor
  change ((descended found cover chart).map X).apply ((cover.toArgument.map X).apply (choice.centre.apply p)) =
    (localRead.map X).apply (choice.centre.apply p) at key
  have atChoice := congrArg (fun map => map.apply (choice.centre.apply p)) (chart.reads X)
  rw [choice.sectionAt p] at key
  exact key.trans (Subtype.ext (Prod.ext
    (congrArg found.call.selected.arguments.identity.apply (atChoice.trans (congrArg (site.chart X).apply (choice.sectionAt p))))
    (congrArg (upperTrace found).apply (atChoice.trans (congrArg (site.chart X).apply (choice.sectionAt p))))))

theorem descended_independent (second : Resolution site.input) (other : CoveredChart second) :
    descended found cover chart = descended found second other :=
  Morphism.ext (funext fun X => (descended_reads found cover chart X).trans (descended_reads found second other X).symm)

def execute : Roof site.input (external P.paths found.call.fixed.premises.data.family.family.total) :=
  SignatureNativeAnchoredJCoverDescent.strictReturn found.call.first.name cover (localCap found cover chart)
    (localTrace found cover chart) (localStarts found cover chart)
    (cap_overlap found cover chart) (trace_overlap found cover chart) found.call.fixed.premises.data

theorem execute_cover : (execute found cover chart).localizedMap =
    (SignatureNativeAnchoredJCoverDescent.coveredReturn found.call.first.name cover (localCap found cover chart)
      (localTrace found cover chart) (localStarts found cover chart) found.call.fixed.premises.data).localizedMap :=
  (SignatureNativeAnchoredJCoverDescent.coveredReturn_descends _ _ _ _ _ _ _ _).symm

theorem execute_reads (X : P.models.Obj) :
    (evaluateLocalized X).map (execute found cover chart).localizedMap = Carrier.graph (((site.chart X).thenMap (argument found)).thenMap
      ((result (SignatureNativeAnchoredJCoverDescent.old found.call.first.name) (cap found.call.first.name) rfl
        (SignatureNativeAnchoredJCoverDescent.upper found.call.first.name)
        (SignatureNativeAnchoredJCoverDescent.cap_reads found.call.first.name) found.call.fixed.premises.data).atEnd true).value) := by
  have evaluated := SignatureNativeAnchoredJReturnRoof.native_evaluates P.paths (SignatureNativeAnchoredJCoverDescent.old found.call.first.name)
    (cap found.call.first.name) rfl (SignatureNativeAnchoredJCoverDescent.upper found.call.first.name)
    (SignatureNativeAnchoredJCoverDescent.cap_reads found.call.first.name) found.call.fixed.premises.data
    (descended found cover chart) X
  rw [descended_reads found cover chart X] at evaluated
  exact evaluated

/-- Check both written calls before producing a roof on the actual caller arity. -/
def readAt (written : Written) : Option ((checked : Checked host scope written) ×
    Roof site.input (external P.paths checked.call.fixed.premises.data.family.family.total)) :=
  (read host scope written).map fun checked => ⟨checked, execute checked cover chart⟩

theorem readAt_replays : readAt cover chart written = some ⟨found, execute found cover chart⟩ := by
  unfold readAt
  rw [read_replays found]
  rfl

end Covered

end
end NatCubical.Glue.Sections.SignatureNativeAnchoredJCheckedRequests
