import CubicalSignatureNativeFreshExternalUniverseTape

namespace NatCubical.Glue.Sections.SignatureNativeFreshPositiveUniverse

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeGraph)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism projection)
open SignatureNativePrefixArityLimits (lift lift_left lift_right)
open SignatureNativePrefixUniverseShapes (weaken weakenMap)
open SignatureNativePrefixTermExpressions (Member nativeObservation)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeFreshExternalUniverseTape (CertifiedRead)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite freshUniverse_endpoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureNativeMixedRecipeCompiler (Leaf Lowered Checked Positive Opening Queries compile_replays)
open SignatureNativeMixedHeadInstallation (bind earlier bind_reads_earlier)
open SignatureNativePrefixProductBinderSections
  (positiveSite positiveOpen positiveOpen_parameter positiveOpen_argument openArgument fresh_positive_beta fresh_positive_replays)
open SignatureNativeRawTapeCompiler (Head)
open SignatureLargeApplication (decodedArgument decodedArgument_at)
open SignatureLexicalChartReindex (observeMember decodedMap_observe)
open SignaturePositiveApplicationRecheck (observed_conversion)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {site : Site P.paths scope} {domainSource : RawTerm} (domain : CodeRead host site domainSource)

private abbrev opened := positiveSite domain
private abbrev body := TypeForm.universeType (Γ := (scope.decoded domain.code).total)
private abbrev formation := TypeForm.inductiveProduct domain.code (body domain)
private abbrev fresh := Section.fresh (original := scope) (formation domain)

/-- The ordinary positive product retains the original fibre and the
    universe declaration at the actual opened argument. -/
def lowered : Lowered (.positive domain.checked (.universeType (scope.decoded domain.code))) site :=
  Lowered.underPositive domain.checked (.universeType (scope.decoded domain.code)) (Positive.fibre domain)
    (Lowered.finish (Leaf.universe (host := host) (opened domain)))

def checked : Checked (host := host) site (.positiveProduct domainSource .typeUniverse) :=
  ⟨formation domain, _, lowered domain⟩

abbrev head : Head host site (.positiveProduct domainSource .typeUniverse) :=
  .lowered (checked domain)

private abbrev bound := bind (lowered domain)
private abbrev U := (opened domain).input
private abbrev root := (lowered domain).next
private abbrev previousIndex := weakenMap (U domain) domain.index

private theorem path_identity {shape : SignatureNativePrefixExpressions.Shape P.paths}
    {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (shape.change (P.models.thenDo (P.models.id (P.paths f).apex) (P.models.id (P.paths f).apex))).thenMap
      (shape.motion f) = shape.motion f := by
  rw [P.models.id_then, shape.change_id]
  rfl

def oldArity : Morphism (bound domain).input (weaken (U domain) site.input) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves f := (path_identity (shape := site.input) f.old).symm

variable {argument : RawTerm} (operand : Member host (bound domain) argument)

abbrev targetCode : Term (scope.bind (formation domain)).total russellUniverse.{u} :=
  Term.named ((fresh domain).parameter.thenMap domain.code.name)

abbrev targetIndex := (oldArity domain).thenMap (previousIndex domain)

variable (atIndex : ∀ X, operand.index.map X = (targetIndex domain).map X)

/-- The chosen recursive member determines the native map into the
    original universe's opened arity, with its whole path action. -/
def argumentArity : Morphism (bound domain).input (weaken (U domain) (U domain)) :=
  lift (previousIndex domain) (projection (root domain).paths) (oldArity domain) operand.native
    (fun X => (atIndex X).symm)

private theorem argument_prior (X : (root domain).models.Obj) :
    ((argumentArity domain operand atIndex).map X).thenMap ((site.selectedOld domain.index).map X.old) =
      Map.identityMap _ :=
  lift_left (previousIndex domain) (projection (root domain).paths) (oldArity domain) operand.native
    (fun Y => (atIndex Y).symm) X

private theorem argument_member (X : (root domain).models.Obj) :
    ((argumentArity domain operand atIndex).map X).thenMap ((site.selectedMember domain.index).map X.old) =
      operand.native.map X :=
  lift_right (previousIndex domain) (projection (root domain).paths) (oldArity domain) operand.native
    (fun Y => (atIndex Y).symm) X

variable {selected : MemberAt (targetCode domain).name}
  (picked : host.atMember (targetCode domain) operand.lexical = some selected)

include picked in
private theorem conversion : host.identity.member operand.member = some selected := by
  unfold Host.atMember at picked
  rw [operand.erased] at picked
  exact picked

private abbrev actual := decodedArgument (fresh domain).parameter domain.code selected

private theorem argument_old (X : (root domain).models.Obj) :
    (((bound domain).chart X).thenMap (actual domain (selected := selected)).name).thenMap domain.kernel.family.projection =
      site.chart X.old :=
  (Map.equal_of_apply_eq fun point =>
    decodedArgument_at (fresh domain).parameter domain.code selected (((bound domain).chart X).apply point)).trans
    (bind_reads_earlier (lowered domain) X)

include picked in
private theorem argument_chart (X : (root domain).models.Obj) :
    ((bound domain).chart X).thenMap (actual domain (selected := selected)).name =
      ((argumentArity domain operand atIndex).map X).thenMap ((opened domain).chart X.old) := by
  let input := (argumentArity domain operand atIndex).map X
  let old := (Russell.decodeFibrant domain.code.name).family.projection
  let payload := (Russell.decoded.reindexFamilyMap domain.code.name).value
  have oldRight : (input.thenMap ((opened domain).chart X.old)).thenMap old = site.chart X.old :=
    (congrArg input.thenMap (site.positive_chart_old domain.code domain.index domain.agrees X.old)).trans
      (congrArg (fun map => map.thenMap (site.chart X.old)) (argument_prior domain operand atIndex X))
  have payloadRight : (input.thenMap ((opened domain).chart X.old)).thenMap payload =
      (operand.native.map X).thenMap (nativeObservation X) :=
    (congrArg input.thenMap (site.positive_chart_payload domain.code domain.index domain.agrees X.old)).trans
      (congrArg (fun map => map.thenMap (nativeObservation X)) (argument_member domain operand atIndex X))
  have payloadLeft : (((bound domain).chart X).thenMap (actual domain (selected := selected)).name).thenMap payload =
      (operand.native.map X).thenMap (nativeObservation X) :=
    (congrArg (((bound domain).chart X).thenMap selected.term.name).thenMap
      (decodedMap_observe (fresh domain).parameter domain.code.name)).trans
      ((congrArg ((bound domain).chart X).thenMap (observed_conversion host.identity (conversion domain operand picked))).trans
        (operand.reads X))
  apply Map.equal_of_apply_eq
  intro d point
  apply (Russell.decoded.reindexLift domain.code.name).ext
  · exact congrArg (fun map => map.apply point) ((argument_old domain X).trans oldRight.symm)
  · exact congrArg (fun map => map.apply point) (payloadLeft.trans payloadRight.symm)

private def evaluated (X : (root domain).models.Obj) :
    Graph (body domain) (((opened domain).chart X.old)) :=
  universeGraph _ X.family.classify

private def retainedDomain : CodeRead host (earlier (lowered domain)) domainSource where
  code := domain.code
  checked := domain.checked
  index := (oldArity domain).thenMap (previousIndex domain)
  agrees X := domain.agrees X.old

private def universeResult {A : Context.{u}} :
    Map (TypeForm.universeType (Γ := A)).formed.total russellUniverse.{u} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

private def resultCode : Term (scope.bind (formation domain)).total russellUniverse.{u} :=
  (SignatureLargeApplication.apply (fresh domain).parameter (body domain).formed (fresh domain).term (fresh domain).over
    (actual domain (selected := selected)) (decodedArgument_at (fresh domain).parameter domain.code selected)).follow universeResult

include picked in
private theorem result_checks :
    RawTerm.code host (scope.bind (formation domain)) (.positiveApply (.variable 0) argument) =
      some (resultCode domain (selected := selected)) := by
  have raw := fresh_positive_replays domain (body domain) operand.checked operand.erased (conversion domain operand picked)
  change (RawTerm.elaborate host _ _).bind Host.asCode = _
  rw [raw]
  rfl


set_option maxHeartbeats 1200000 in
include picked in
private theorem application_classifier (X : (root domain).models.Obj) :
    ((bound domain).chart X).thenMap (resultCode domain (selected := selected)).name =
      ((argumentArity domain operand atIndex).map X).thenMap X.family.classify := by
  let input := (argumentArity domain operand atIndex).map X
  let opening := positiveOpen (retainedDomain domain) X
  let selectedArgument := ((bound domain).chart X).thenMap (actual domain (selected := selected)).name
  let tuple := openArgument domain.kernel.family.projection (site.chart X.old) (Map.identityMap _) selectedArgument
    (argument_old domain X)
  have tuple_exact : tuple = input.thenMap opening.forward := by
    apply Map.equal_of_apply_eq
    intro d point
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (fun map => map.apply point)
        ((congrArg input.thenMap (positiveOpen_parameter (retainedDomain domain) X)).trans
          (argument_prior domain operand atIndex X))).symm
    · exact congrArg (fun map => map.apply point)
        ((argument_chart domain operand atIndex picked X).trans
          (congrArg input.thenMap (positiveOpen_argument (retainedDomain domain) X).symm))
  have atInput : tuple.thenMap opening.backward = input := by
    rw [tuple_exact]
    exact Map.equal_of_apply_eq fun point => opening.backward_forward (input.apply point)
  have calculation := fresh_positive_beta (retainedDomain domain) (body domain) (evaluated domain) X
    (actual domain (selected := selected)) (decodedArgument_at (fresh domain).parameter domain.code selected)
  exact (congrArg (fun name => name.thenMap (universeResult (A := (scope.decoded domain.code).total))) calculation).trans
    (congrArg (fun name => name.thenMap X.family.classify) atInput)

private abbrev universeRead :
    Read (P := P.adjoinUniverse (U domain)) host (freshSite (opened domain)) (.variable 0) :=
  ⟨.fresh _, PUnit.unit⟩

private abbrev resultFamily :=
  reindex (universeRead domain).tree.evaluate.endpoint (argumentArity domain operand atIndex)

include picked in
private theorem resultNames (X : (root domain).models.Obj) :
    ((resultFamily domain operand atIndex).family X).classify =
      ((bound domain).chart X).thenMap (resultCode domain (selected := selected)).name := by
  let arity := argumentArity domain operand atIndex
  have family : (universeRead domain).tree.evaluate.endpoint.family X = X.family :=
    congrArg (fun (entry : SignatureNativePrefixCodeLineModels.Endpoint (weaken (U domain) (U domain))) => entry.family X)
      (freshUniverse_endpoint host (opened domain))
  exact (classify_reindex _ (arity.map X)).trans
    ((congrArg (arity.map X).thenMap (congrArg Fibrant.classify family)).trans
      (application_classifier domain operand atIndex picked X).symm)

private def meaning : Meaning host (bound domain) (.positiveApply (.variable 0) argument) :=
  ⟨resultCode domain, result_checks domain operand picked,
    Action.ofEndpoint (bound domain) (resultFamily domain operand atIndex) (resultNames domain operand atIndex picked)⟩

/-- Read and certify the selected classifier in the actual opened
    universe, at the recursively interpreted argument. -/
def interpret : CertifiedRead host (bound domain) (.positiveApply (.variable 0) argument) :=
  let arity := argumentArity domain operand atIndex
  let same : (meaning domain operand atIndex picked).endpoint = resultFamily domain operand atIndex :=
    Action.ofEndpoint_exact (bound domain) (resultFamily domain operand atIndex)
    (resultNames domain operand atIndex picked)
  ⟨Read.known (meaning domain operand atIndex picked)
      (same.symm ▸ reindexMotions (universeRead domain).tree.evaluate.endpoint arity
        ((universeRead domain).tree.motions (universeRead domain).leaves)),
    ((SignatureNativePrefixDecodedDeclarationCertificates.fresh host (opened domain)).reindex arity
      ((root domain).generated_supported (bound domain).generated)
      ((root domain).generated_supported (freshSite (opened domain)).generated)).changeEndpoint same.symm⟩

/-- Read the host's actual conversion to the weakened domain. The
    recursive semantic argument must select the installed positive fibre. -/
def read : Option (CertifiedRead host (bound domain) (.positiveApply (.variable 0) argument)) := by
  classical
  exact (host.atMember (targetCode domain) operand.lexical).attach.bind fun chosen =>
    if aligned : ∀ X, operand.index.map X = (targetIndex domain).map X then
      some (interpret domain operand aligned chosen.property)
    else none

theorem read_replays :
    read domain operand = some (interpret domain operand atIndex picked) := by
  classical
  unfold read
  rw [Option.attach_eq_some _ ⟨selected, picked⟩]
  simp only [Option.bind_some, dite_eq_left atIndex]

private def candidateOpening :
    {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {reached : Site P.paths lastScope} →
    Opening host P recipe site last reached → Option ((domainSource : RawTerm) × CodeRead host site domainSource)
  | _, _, _, _, _, _, _, _, .positive _ _ (.fibre selected) _ => some ⟨_, selected⟩
  | _, _, _, _, _, _, _, _, _ => none

private def candidate {written : RawType} (installed : Head host site written) :
    Option ((domainSource : RawTerm) × CodeRead host site domainSource) :=
  match installed with
  | .lowered installed => candidateOpening installed.result.opening
  | _ => none

private abbrev Installed (host : Host.{u}) (site : Site P.paths scope) :=
  (written : RawType) × Head host site written

structure Recognized {written : RawType} (installed : Head host site written) where
  source : RawTerm
  domain : CodeRead host site source
  exactHead : (⟨_, head domain⟩ : Installed host site) = ⟨written, installed⟩

def recognize {written : RawType} (installed : Head host site written) : Option (Recognized installed) := by
  classical
  exact (candidate installed).bind fun selected =>
    if exactHead : (⟨_, head selected.2⟩ : Installed host site) = ⟨written, installed⟩ then
      some ⟨selected.1, selected.2, exactHead⟩
    else none

theorem recognize_head : recognize (head domain) = some ⟨domainSource, domain, rfl⟩ := by
  unfold recognize
  have selected : candidate (head domain) = some ⟨domainSource, domain⟩ := rfl
  rw [selected, Option.bind_some]
  have aligned : (⟨_, head domain⟩ : Installed host site) = ⟨_, head domain⟩ := rfl
  rw [dite_eq_left aligned]

private abbrev Application (installed : Installed host site) (argument : RawTerm) :=
  Member host installed.2.bound argument →
    Option (CertifiedRead host installed.2.bound (.positiveApply (.variable 0) argument))

/-- Pull the fresh application from the ordinary head actually selected
    by the tape. Its body comes from the installed terminal universe. -/
def readInstalled {written : RawType} (installed : Head host site written)
    (operand : Member host installed.bound argument) :
    Option (CertifiedRead host installed.bound (.positiveApply (.variable 0) argument)) :=
  (recognize installed).bind fun selected =>
    (selected.exactHead ▸ (fun value => read selected.domain value) :
      Application ⟨written, installed⟩ argument) operand

theorem compile_installs (queries : Queries host P)
    (chosen : queries.positive site domain.checked = some (.fibre domain)) :
    SignatureNativeMixedRecipeCompiler.compile queries site (.positiveProduct domainSource .typeUniverse) =
      some (checked domain) := by
  apply compile_replays queries (.positive domain.checked (.universeType _))
  simp only [SignatureNativeMixedRecipeCompiler.lower, chosen]
  rfl

theorem readInstalled_replays :
    readInstalled (head domain) operand = some (interpret domain operand atIndex picked) := by
  unfold readInstalled
  rw [recognize_head, Option.bind_some]
  exact read_replays domain operand atIndex picked
end
end NatCubical.Glue.Sections.SignatureNativeFreshPositiveUniverse
