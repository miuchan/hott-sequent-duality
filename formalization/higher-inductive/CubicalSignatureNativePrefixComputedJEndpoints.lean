import CubicalSignatureNativePrefixCodeLineEndpointSubstitution
import CubicalSignatureNativePrefixLexicalSites
import CubicalSignatureKaposiKovacsDisplayedUniversePathCompatibility
import CubicalSignatureKaposiKovacsDisplayedScopedApplications

namespace NatCubical.Glue.Sections.SignatureNativePrefixComputedJEndpoints

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedProductRecursion (ValueOver)
open SignatureKaposiKovacsDisplayedMixedSpine (Plan Cursor)
open SignatureKaposiKovacsDisplayedRecursiveArgument
  (CodeStage Stage Source codePositiveSite codePositiveStep liftByCode)
open SignatureKaposiKovacsDisplayedMixedArgument (Domain)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

namespace Tail

open SignatureKaposiKovacsDisplayedMixedSpine.Shape (positiveArgument positiveNext universeCode codeAt)

variable {host : Host.{u}} {origin scope : Scope.{u}} {R P Q : Context.{u}}
  {erase : Map R scope.total} {over : Map P origin.total} {producer operand domainSource : RawTerm}
  {domain : Term origin.total russellUniverse.{u}}
  {domainRead : RawTerm.code host origin domainSource = some domain}
  {value : ValueOver (.inductiveProduct domain .universeType) over Q}
  {witness : CodeWitness (over.thenMap domain.name)}
  (cursor : Cursor (Plan.positive (read := domainRead) witness (.done (positiveNext value witness))) erase producer)
  (argument : Reading host erase operand)
  (selected : Source argument domain cursor.change)
  (compatible : (codePositiveSite cursor selected).thenMap (Domain.ofValue (positiveArgument value) witness).codeAt =
    argument.displayedCode)

private abbrev chosen := liftByCode (Domain.ofValue (positiveArgument value) witness)
  (codePositiveSite cursor selected) compatible

abbrev resultCursor := codePositiveStep cursor selected (chosen cursor argument selected compatible)

/-- The universe name is produced by the genuine native positive cut on the
    selected compound member. The displayed cut retains the whole operand. -/
def checked : CheckedCode host erase (.positiveApply producer operand) :=
  (resultCursor cursor argument selected compatible).finish

theorem reads :
    ((CodeStage.ofCursor cursor).positive argument).bind CodeStage.finish =
      some (checked cursor argument selected compatible) := by
  exact (congrArg (fun step : Option (CodeStage host erase (.positiveApply producer operand)) =>
    step.bind CodeStage.finish) (CodeStage.positive_byCode_exact cursor argument selected compatible)).trans rfl

/-- The classifier is read at the actual terminal evaluation of the producer. -/
theorem name_reads :
    (resultCursor cursor argument selected compatible).displayed.thenMap
      ((Plan.done (host := host) (positiveNext value witness)).family.family.projection.thenMap
        (codeAt (positiveNext value witness))) =
      erase.thenMap (checked cursor argument selected compatible).code.name :=
  congrArg (fun name => name.thenMap (universeCode (scope := origin.decoded domain)))
    (resultCursor cursor argument selected compatible).reads

end Tail

namespace Rebuild

open SignatureNativePrefixCodeLineEndpointPaths (readSame)

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {paths : Paths carrier}
  {S : Shape paths} (entry : Endpoint S) {F : ∀ X, Fibrant.{u+1,u} (S.space X)}
  (same : entry.family = F)

private def change {X Y : C.Obj} (f : C.Hom X Y) :
    FamilyMap (F X).family.projection (F Y).family.projection (S.change f) :=
  same ▸ entry.change f

/-- Change only the chosen display presentation of a strict endpoint.
    The action on arrows is transported along exact family equality. -/
def endpoint : Endpoint S where
  family := F
  change := change entry same
  map_id X := by
    cases same
    exact entry.map_id X
  map_comp f g := by
    cases same
    exact entry.map_comp f g

theorem endpoint_eq : endpoint entry same = entry := by
  cases same
  cases entry
  rfl

theorem change_reads {X Y : C.Obj} (f : C.Hom X Y) :
    ((endpoint entry same).change f).value.thenMap
      (readSame (congrFun same Y)) =
    (readSame (congrFun same X)).thenMap (entry.change f).value := by
  cases same
  rfl

end Rebuild

section Endpoint

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {paths : Paths carrier}
  {scope : Scope.{u}} {host : Host.{u}} (site : Site paths scope) {D : Shape paths}
  (old : Endpoint D) (evaluation : Morphism site.input D) {producer start motive method point proof : RawTerm}

/-- At each model the last binder of the universe-valued producer is cut
    with the actual checked universe eliminator. The producer's semantic map
    factors on its terminal coordinates through the earlier declared family. -/
structure EvaluationAt (X : C.Obj) where
  startCode : CheckedCode host (site.chart X) start
  body : CheckedCode host (SignatureKaposiKovacsDisplayedGeneralCodeMotive.openedErase startCode) motive
  branch : Reading host (site.chart X) method
  prepared : SignatureKaposiKovacsDisplayedGeneralCodeMotive.Checked startCode body branch
  reached : CheckedCode host (site.chart X) point
  path : SignatureKaposiKovacsDisplayedGeneralCodeMotive.PathInput startCode reached proof
  call : SignatureKaposiKovacsDisplayedGeneralCodeMotive.Checked.JCall prepared reached path
  origin : Scope.{u}
  domainSource : RawTerm
  domain : Term origin.total russellUniverse.{u}
  domainRead : RawTerm.code host origin domainSource = some domain
  prefixContext : Context.{u}
  productContext : Context.{u}
  over : Map prefixContext origin.total
  value : ValueOver (.inductiveProduct domain .universeType) over productContext
  witness : CodeWitness (over.thenMap domain.name)
  cursor : Cursor (Plan.positive (read := domainRead) witness
    (.done (SignatureKaposiKovacsDisplayedMixedSpine.Shape.positiveNext value witness))) (site.chart X) producer
  selected : Source call.reading domain cursor.change
  compatible : (codePositiveSite cursor selected).thenMap
    (Domain.ofValue (SignatureKaposiKovacsDisplayedMixedSpine.Shape.positiveArgument value) witness).codeAt =
      call.reading.displayedCode
  factor : Map _ (D.space X)
  classifies : SignatureKaposiKovacsDisplayedMixedSpine.Shape.codeAt
    (SignatureKaposiKovacsDisplayedMixedSpine.Shape.positiveNext value witness) =
      factor.thenMap (old.family X).classify
  selectedSite : (Tail.resultCursor cursor call.reading selected compatible).displayed.thenMap
    ((Plan.done (host := host) (SignatureKaposiKovacsDisplayedMixedSpine.Shape.positiveNext value witness)).family.family.projection.thenMap factor) =
      evaluation.map X

namespace EvaluationAt

variable {site old evaluation} {X : C.Obj}
  (atSite : EvaluationAt (host := host) (producer := producer) (start := start) (motive := motive)
    (method := method) (point := point) (proof := proof) site old evaluation X)

abbrev checked := Tail.checked atSite.cursor atSite.call.reading atSite.selected atSite.compatible

theorem replays :
    ((CodeStage.ofCursor atSite.cursor).positive atSite.call.reading).bind CodeStage.finish = some atSite.checked :=
  Tail.reads atSite.cursor atSite.call.reading atSite.selected atSite.compatible

theorem source_reads :
    RawTerm.code host scope (.positiveApply producer (.codeJ start motive method point proof)) =
      some atSite.checked.code :=
  atSite.checked.checked

section Scoped

open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader evaluate readCode readMember readCodePath readCode_positiveApply readMember_codeJ_succ)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (readReflexivePath)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (read_j_eq_some_iff)

variable (reader : Reader host (site.chart X)) (depth : Nat)

/-- Replay the full scoped computation from the real producer head and the
    immediate checks for J. The path is the actual one chosen by the
    reflexive-first reader, including its whole proof when declared. -/
theorem readScoped
    (functionRead : evaluate (depth+1) reader producer = some (.stage (.code (CodeStage.ofCursor atSite.cursor))))
    (startRead : readCode (depth+1) reader start = some atSite.startCode)
    (methodRead : readMember (depth+1) reader method = some atSite.branch)
    (pointRead : readCode (depth+1) reader point = some atSite.reached)
    (bodyRead : readCode depth (reader.openCode atSite.startCode) motive = some atSite.body)
    (pathRead : (readReflexivePath atSite.startCode atSite.reached proof).orElse (fun _ =>
      (readCodePath (depth+1) reader proof).bind (fun path => path.checkInput atSite.startCode atSite.reached)) =
        some atSite.path) :
    readCode (depth+1) reader (.positiveApply producer (.codeJ start motive method point proof)) =
      some atSite.checked := by
  have computed := (read_j_eq_some_iff atSite.startCode atSite.reached atSite.body atSite.branch
    atSite.path atSite.call.reading).mpr ⟨atSite.prepared, atSite.call, rfl⟩
  have argumentRead := readMember_codeJ_succ reader depth startRead methodRead pointRead bodyRead pathRead computed
  have stepped :
      (Stage.code (CodeStage.ofCursor atSite.cursor)).positive atSite.call.reading =
        some (.code (CodeStage.ofCursor (Tail.resultCursor atSite.cursor atSite.call.reading atSite.selected atSite.compatible))) :=
    congrArg (fun value => value.map Stage.code)
      (CodeStage.positive_byCode_exact atSite.cursor atSite.call.reading atSite.selected atSite.compatible)
  exact readCode_positiveApply reader (depth+1) functionRead argumentRead stepped rfl

end Scoped

theorem classifier :
    (site.chart X).thenMap atSite.checked.code.name = (evaluation.map X).thenMap (old.family X).classify := by
  let cursor := Tail.resultCursor atSite.cursor atSite.call.reading atSite.selected atSite.compatible
  let body := SignatureKaposiKovacsDisplayedMixedSpine.Shape.positiveNext atSite.value atSite.witness
  let project := (Plan.done (host := host) body).family.family.projection
  exact (Tail.name_reads atSite.cursor atSite.call.reading atSite.selected atSite.compatible).symm.trans
    ((congrArg (fun name => cursor.displayed.thenMap (project.thenMap name)) atSite.classifies).trans
      (congrArg (fun map => map.thenMap (old.family X).classify) atSite.selectedSite))

/-- Equality of chosen fibrant families follows from the terminal
    classifier square. It includes the original chosen Kan operations. -/
theorem family_exact :
    (old.family X).reindex (evaluation.map X) =
      (Russell.decodeFibrant atSite.checked.code.name).reindex (site.chart X) :=
  (congrArg (fun family => family.reindex (evaluation.map X))
    (Russell.decodeFibrant_classify (old.family X)).symm).trans
    ((Russell.decodeFibrant_reindex _ _).trans
      ((congrArg Russell.decodeFibrant atSite.classifier.symm).trans (Russell.decodeFibrant_reindex _ _).symm))

end EvaluationAt

variable (checks : ∀ X, EvaluationAt (host := host) (producer := producer) (start := start) (motive := motive)
  (method := method) (point := point) (proof := proof) site old evaluation X)

private abbrev reindexed : Endpoint site.input :=
  SignatureNativePrefixCodeLineEndpointSubstitution.reindex old evaluation

private theorem computed_families :
    (reindexed site old evaluation).family =
      (fun X => (Russell.decodeFibrant (checks X).checked.code.name).reindex (site.chart X)) :=
  funext fun X => (checks X).family_exact

/-- The endpoint's displayed families are literally the decoders of the
    checked producer result. Its strict maps come from the selected old family. -/
def endpoint : Endpoint site.input :=
  Rebuild.endpoint (reindexed site old evaluation) (computed_families site old evaluation checks)

theorem endpoint_eq : endpoint site old evaluation checks = reindexed site old evaluation :=
  Rebuild.endpoint_eq _ _

theorem endpoint_family (X : C.Obj) :
    (endpoint site old evaluation checks).family X =
      (Russell.decodeFibrant (checks X).checked.code.name).reindex (site.chart X) := rfl

theorem endpoint_classifier (X : C.Obj) :
    ((endpoint site old evaluation checks).family X).classify =
      (site.chart X).thenMap (checks X).checked.code.name :=
  (congrArg (fun result => (result.family X).classify) (endpoint_eq site old evaluation checks)).trans
    ((SignatureNativeCodeLineGeometry.classify_reindex (old.family X) (evaluation.map X)).trans
      (checks X).classifier.symm)

/-- Read a computed fibre member in the earlier declared display at the
    selected evaluation site. This is the actual Cartesian inclusion. -/
def includeFamily (X : C.Obj) :
    FamilyMap ((endpoint site old evaluation checks).family X).family.projection
      (old.family X).family.projection (evaluation.map X) :=
  (old.family X).family.realizedMap (evaluation.map X)
    (congrArg Fibrant.family (congrFun (computed_families site old evaluation checks) X))

def includeFamily_lift (X : C.Obj) : (includeFamily site old evaluation checks X).Lift :=
  (old.family X).family.realizedLift (evaluation.map X)
    (congrArg Fibrant.family (congrFun (computed_families site old evaluation checks) X))

theorem includeFamily_payload (X : C.Obj) {d : Nat}
    (member : ((endpoint site old evaluation checks).family X).family.total.At d) :
    HEq ((includeFamily site old evaluation checks X).value.apply member).2 member.2 :=
  (old.family X).family.realizedMap_value (evaluation.map X)
    (congrArg Fibrant.family (congrFun (computed_families site old evaluation checks) X)) member

/-- Computed endpoint maps and the earlier declared strict maps agree on
    the entire selected member, so they retain arbitrary fibre maps. -/
theorem change_reads {X Y : C.Obj} (f : C.Hom X Y) :
    ((endpoint site old evaluation checks).change f).value.thenMap (includeFamily site old evaluation checks Y).value =
      (includeFamily site old evaluation checks X).value.thenMap (old.change f).value := by
  let source := reindexed site old evaluation
  let actual := fun X => (Russell.decodeFibrant (checks X).checked.code.name).reindex (site.chart X)
  let same : source.family = actual := computed_families site old evaluation checks
  have generic (F : ∀ X, Fibrant.{u+1,u} (site.input.space X)) (agree : source.family = F) :
      ((Rebuild.endpoint source agree).change f).value.thenMap
        ((old.family Y).family.realizedMap (evaluation.map Y)
          (congrArg Fibrant.family (congrFun agree Y))).value =
      ((old.family X).family.realizedMap (evaluation.map X)
        (congrArg Fibrant.family (congrFun agree X))).value.thenMap (old.change f).value := by
    cases agree
    exact SignatureNativePrefixCodeLineEndpointSubstitution.change_reads old evaluation f
  exact generic actual same

theorem endpoint_exactPaths (exact : ExactPaths old) : ExactPaths (endpoint site old evaluation checks) :=
  (endpoint_eq site old evaluation checks).symm ▸
    SignatureNativePrefixCodeLineEndpointSubstitution.exactPaths old evaluation exact

theorem code_unique (X Y : C.Obj) : (checks X).checked.code = (checks Y).checked.code :=
  Option.some.inj ((checks X).source_reads.symm.trans (checks Y).source_reads)

end Endpoint
end
end NatCubical.Glue.Sections.SignatureNativePrefixComputedJEndpoints
