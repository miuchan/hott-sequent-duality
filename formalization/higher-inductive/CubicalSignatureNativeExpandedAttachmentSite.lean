import CubicalSignatureNativeAttachmentLexicalContinuation
import CubicalSignatureNativeAlgebraFieldMaps
import CubicalSignatureNativePrefixDecodedMemberSites

namespace NatCubical.Glue.Sections.SignatureNativeExpandedAttachmentSite

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType checkSignature)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureDeclaredVariableReplay (hereMap)
open SignatureLexicalChartReindex (observeMember observe_lift)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeGraph)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativeCheckedGuardedTelescope (CheckedHead rule installed)
open SignatureNativeGuardedAttachmentCandidates (attachment)
open SignatureNativeSmallAttachmentPrefix (guardedMotion weaken weakenMap selectedCell selectedCell_over)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (liftValue liftValue_over liftValue_reads)
open SignatureNativePrefixUniversePaths
  (trajectory trajectory_projects trajectory_lower trajectory_upper trajectory_graph)
open SignatureNativeAttachmentLexicalContinuation (retain)
open SignatureNativePrefixProductBinderSections (boundSite boundSite_old boundSite_fresh)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} (head : CheckedHead.{u,v} host site written formed)

private abbrev installedAttachment := attachment (rule head)
private abbrev installedMotion := guardedMotion (rule head)
private abbrev inner := retain (installedAttachment head) (installedMotion head) head.terminalSite
private abbrev result := weakenMap (installedAttachment head) (installedMotion head) (rule head).result

/-- The actual small family chosen after the guarded attachment,
    with its native display maps and full path motion. -/
def chosen : Endpoint (weaken (installedAttachment head) (installedMotion head) head.result) where
  family X := X.family
  change f := f.display.value
  map_id _ := rfl
  map_comp _ _ := rfl

def chosenMotion : Motions (chosen head) where
  value f := trajectory f.display
  projects f := trajectory_projects f.display
  lower f := trajectory_lower f.display
  upper f := trajectory_upper f.display
  graph f := trajectory_graph f.display

/-- Restrict the actual expanded family to the whole original
    terminal argument, with the literal result index unchanged. -/
abbrev expanded := reindex (chosen head) (result head)
abbrev expandedMotion := reindexMotions (chosen head) (result head) (chosenMotion head)

private theorem actual_index :
    (selectedCell (rule head)).thenMap (projection (chosen head) (chosenMotion head)) =
      (Morphism.id (inner head).input).thenMap (result head) :=
  (selectedCell_over (rule head)).trans (Morphism.ext rfl)

/-- Read the actual new constructor in the expanded display at the
    original result index, also along whole earlier-model paths. -/
def actualMember : Morphism (inner head).input (total (expanded head) (expandedMotion head)) :=
  liftValue (chosen head) (chosenMotion head) (result head) (Morphism.id _)
    (selectedCell (rule head)) (actual_index head)

theorem actualMember_over :
    (actualMember head).thenMap (projection (expanded head) (expandedMotion head)) = Morphism.id _ :=
  liftValue_over (chosen head) (chosenMotion head) (result head) (Morphism.id _)
    (selectedCell (rule head)) (actual_index head)

theorem actualMember_reads :
    (actualMember head).thenMap
      (SignatureNativePrefixDecodedMemberSites.includeTotal (chosen head) (chosenMotion head) (result head)) =
      selectedCell (rule head) :=
  liftValue_reads (chosen head) (chosenMotion head) (result head) (Morphism.id _)
    (selectedCell (rule head)) (actual_index head)

abbrev codeScope := head.terminalScope.bind .universeType

private def universeSection (X : (installed head).models.Obj) :
    Graph .universeType ((inner head).chart X) :=
  universeGraph ((inner head).chart X) ((expanded head).family X).classify

/-- Give the actual expanded result its own checked universe slot.
    The prior opened chart and all old arguments are retained. -/
def codeSite : Site (installed head).paths (codeScope head) :=
  boundSite (inner head) (universeSection head)

abbrev code := (CodeEntry.fresh head.terminalScope).code
abbrev memberType := TypeForm.decoded (code head)

theorem code_checked : RawTerm.code host (codeScope head) (.variable 0) = some (code head) :=
  (CodeEntry.fresh head.terminalScope).read host

theorem code_old (X : (installed head).models.Obj) :
    ((codeSite head).chart X).thenMap (baseProjection (scope := head.terminalScope) .universeType) =
      (head.terminalSite.chart X.old) :=
  boundSite_old (inner head) (universeSection head) X

theorem code_reads (X : (installed head).models.Obj) :
    ((codeSite head).chart X).thenMap (code head).name = ((expanded head).family X).classify :=
  CodeEntry.fresh_name (universeSection head X)

private abbrev kernel := Russell.decodeFibrant (code head).name

theorem decoded_reads (X : (installed head).models.Obj) :
    (kernel head).reindex ((codeSite head).chart X) = (expanded head).family X :=
  (Russell.decodeFibrant_reindex _ _).trans ((congrArg Russell.decodeFibrant (code_reads head X)).trans
    (Russell.decodeFibrant_classify ((expanded head).family X)))

private theorem readSame_projection {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (readSame same).thenMap F.family.projection = G.family.projection := by
  cases same
  rfl

private def memberSection (X : (installed head).models.Obj) :
    Graph (memberType head) ((codeSite head).chart X) where
  value := (((actualMember head).map X).thenMap (readSame (decoded_reads head X))).thenMap
    ((kernel head).family.reindexFamilyMap ((codeSite head).chart X)).value
  over := Map.equal_of_apply_eq fun point =>
    (((kernel head).family.reindexFamilyMap ((codeSite head).chart X)).over
      ((readSame (decoded_reads head X)).apply (((actualMember head).map X).apply point))).trans
        (congrArg ((codeSite head).chart X).apply
          ((congrArg (fun map => map.apply (((actualMember head).map X).apply point))
            (readSame_projection (decoded_reads head X))).trans
              (congrArg (fun map => (map.map X).apply point) (actualMember_over head))))

abbrev memberScope := (codeScope head).bind (memberType head)

/-- Bind the original selected constructor in the freshly classified
    family, on its actual evaluated terminal argument. -/
def memberSite : Site (installed head).paths (memberScope head) :=
  boundSite (codeSite head) (memberSection head)

theorem member_old (X : (installed head).models.Obj) :
    ((memberSite head).chart X).thenMap (baseProjection (scope := codeScope head) (memberType head)) =
      (codeSite head).chart X :=
  boundSite_old (codeSite head) (memberSection head) X

theorem previous_chart (X : (installed head).models.Obj) :
    (((memberSite head).chart X).thenMap (baseProjection (scope := codeScope head) (memberType head))).thenMap
      (baseProjection (scope := head.terminalScope) .universeType) = head.terminalSite.chart X.old :=
  (congrArg (fun map => map.thenMap (baseProjection (scope := head.terminalScope) .universeType))
    (member_old head X)).trans (code_old head X)

abbrev expandedEntry := (CodeEntry.fresh head.terminalScope).weaken (memberType head)

theorem expanded_code_checked : RawTerm.code host (memberScope head) (.variable 1) = some (expandedEntry head).code :=
  (expandedEntry head).read host

theorem expanded_code_reads (X : (installed head).models.Obj) :
    ((memberSite head).chart X).thenMap (expandedEntry head).code.name = ((expanded head).family X).classify :=
  (congrArg ((memberSite head).chart X).thenMap ((CodeEntry.fresh head.terminalScope).weaken_name (memberType head))).trans
    ((congrArg (fun map => map.thenMap (code head).name) (member_old head X)).trans (code_reads head X))

/-- The downstream written expanded code is the actual chosen native
    display and has its strict reindexed motion. -/
def expandedMeaning : Meaning host (memberSite head) (.variable 1) :=
  ⟨(expandedEntry head).code, expanded_code_checked head,
    Action.ofEndpoint (memberSite head) (expanded head) (fun X => (expanded_code_reads head X).symm)⟩

theorem expandedMeaning_exact : (expandedMeaning head).endpoint = expanded head :=
  Action.ofEndpoint_exact (memberSite head) (expanded head) (fun X => (expanded_code_reads head X).symm)

def expandedMeaning_motion : Motions (expandedMeaning head).endpoint :=
  (expandedMeaning_exact head).symm ▸ expandedMotion head

/-- An earlier code address is shifted by the actual two new binders,
    with its original complete observation retained. -/
def previousEntry {slot : Nat} (before : CodeEntry head.terminalScope slot) :
    CodeEntry (memberScope head) ((slot+1)+1) :=
  (before.weaken .universeType).weaken (memberType head)

theorem previous_code_reads {slot : Nat} (before : CodeEntry head.terminalScope slot) (X : (installed head).models.Obj) :
    ((memberSite head).chart X).thenMap (previousEntry head before).code.name =
      (head.terminalSite.chart X.old).thenMap before.code.name :=
  (congrArg ((memberSite head).chart X).thenMap ((before.weaken .universeType).weaken_name (memberType head))).trans
    ((congrArg (fun map => map.thenMap (before.weaken .universeType).code.name) (member_old head X)).trans
      ((congrArg ((codeSite head).chart X).thenMap (before.weaken_name .universeType)).trans
        (congrArg (fun map => map.thenMap before.code.name) (code_old head X))))

abbrev memberCode := (baseProjection (scope := codeScope head) (memberType head)).thenMap (code head).name

def lexicalMember : MemberAt (memberCode head) :=
  SignatureLexical.member (baseProjection (scope := codeScope head) (memberType head)) (code head).name
    (hereMap (memberType head)).value (hereMap (memberType head)).over

abbrev freshValue := (Section.fresh (original := codeScope head) (memberType head)).value

theorem member_checked : RawTerm.elaborate host (memberScope head) (.variable 0) = some (freshValue head) :=
  rfl

theorem member_erased : (freshValue head).eraseCore = some (.member (memberCode head) (lexicalMember head)) :=
  rfl

theorem member_code : (expandedEntry head).code.name = memberCode head :=
  (CodeEntry.fresh head.terminalScope).weaken_name (memberType head)

private theorem projection_classifies {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (readSame same).thenMap (Russell.classifyTotal F).value = (Russell.classifyTotal G).value := by
  cases same
  rfl

private theorem memberSection_observed (X : (installed head).models.Obj) :
    (memberSection head X).value.thenMap (Russell.decoded.reindexFamilyMap (code head).name).value =
      ((actualMember head).map X).thenMap (Russell.classifyTotal ((expanded head).family X)).value :=
  (congrArg (((actualMember head).map X).thenMap (readSame (decoded_reads head X))).thenMap
    (SignatureKaposiKovacsDisplayedPathOverChange.classify_relative (code head).name ((codeSite head).chart X)).symm).trans
      (congrArg ((actualMember head).map X).thenMap (projection_classifies (decoded_reads head X)))

/-- The checked fresh member observes the actual selected constructor
    in its enlarged family, on the whole original terminal input. -/
theorem member_observation (X : (installed head).models.Obj) :
    ((memberSite head).chart X).thenMap (observeMember (lexicalMember head)) =
      ((actualMember head).map X).thenMap (Russell.classifyTotal ((expanded head).family X)).value :=
  let reads := observe_lift (baseProjection (scope := codeScope head) (memberType head)) (code head).name
    (hereMap (memberType head)).value (hereMap (memberType head)).over
  (congrArg ((memberSite head).chart X).thenMap reads).trans
    ((congrArg (fun map => map.thenMap (Russell.decoded.reindexFamilyMap (code head).name).value)
      ((memberSection head X).lift_value)).trans (memberSection_observed head X))

end
end NatCubical.Glue.Sections.SignatureNativeExpandedAttachmentSite
