import CubicalSignatureNativeLocalizedEndpointCertificateReplay
import CubicalSignatureNativeResolvedInstalledCode
import CubicalSignatureNativeBatchedComputedIdentity

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedEndpointReconstruction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativeEndpointCertificateDescent (Comparison)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths endpoint constant)
open BoundSides (CubeSub)

universe u
noncomputable section

section Reconstruct

variable {B : Context.{u}} {P : Prefix B} {A : Shape P.paths} (resolution : Resolution A)
  (families : ∀ X : P.models.Obj, Fibrant.{u+1,u} (A.space X))
  (upper : Endpoint resolution.arity)

/-- The objectwise chart uses the written chosen families. It keeps the
    entire Cartesian payload, without a downstairs action or motion. -/
structure FamilyChart where
  read : ∀ X, FamilyMap (upper.family X).family.projection (families X).family.projection (resolution.toArgument.map X)
  lifts : ∀ X, (read X).Lift

variable {resolution families upper} (chart : FamilyChart resolution families upper) (moves : Motions upper)

/-- Exact invariance can be tested entirely in the upstairs endpoint.
    Read payloads are compared on each strict model arrow and, separately,
    on the entire chosen model trajectory. -/
structure Invariant : Prop where
  change : ∀ {X Y} (f : P.models.Hom X Y) {d : Nat} {a b : (upper.family X).family.total.At d},
    (chart.read X).value.apply a = (chart.read X).value.apply b →
      (chart.read Y).value.apply ((upper.change f).value.apply a) =
      (chart.read Y).value.apply ((upper.change f).value.apply b)
  motion : ∀ {X Y} (f : P.models.Hom X Y) {d : Nat} {a b : (upper.family (P.paths f).apex).family.total.At d},
    (chart.read (P.paths f).apex).value.apply a = (chart.read (P.paths f).apex).value.apply b →
      (chart.read Y).value.apply ((moves.value f).apply a) =
      (chart.read Y).value.apply ((moves.value f).apply b)

private abbrev baseLift (X : P.models.Obj) := (resolution.uniform X).contractedFibres

private def choose (X : P.models.Obj) : Map (families X).family.total (upper.family X).family.total :=
  liftMap (chart.lifts X) ((families X).family.projection.thenMap (baseLift (resolution := resolution) X).centre)
    (Map.identityMap _) (fun point => ((baseLift (resolution := resolution) X).sectionAt ((families X).family.projection.apply point)).symm)

private theorem choose_reads (X : P.models.Obj) {d : Nat} (point : (families X).family.total.At d) :
    (chart.read X).value.apply ((choose chart X).apply point) = point :=
  (chart.lifts X).lift_value _ _ _

private def downstairsChange {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    FamilyMap (families X).family.projection (families Y).family.projection (A.change f) where
  value := (choose chart X).thenMap ((upper.change f).value.thenMap (chart.read Y).value)
  over point := by
    let picked := (choose chart X).apply point
    exact ((chart.read Y).over ((upper.change f).value.apply picked)).trans
      ((congrArg (resolution.toArgument.map Y).apply ((upper.change f).over picked)).trans
        ((congrArg (fun map => map.apply ((upper.family X).family.projection.apply picked))
          (resolution.toArgument.natural f)).symm.trans
          ((congrArg (A.change f).apply ((chart.read X).over picked)).symm.trans
            (congrArg (fun value => (A.change f).apply ((families X).family.projection.apply value))
              (choose_reads chart X point)))))

variable (invariant : Invariant chart moves)

include invariant in
private theorem change_reads {X Y : P.models.Obj} (f : P.models.Hom X Y) {d : Nat}
    (point : (upper.family X).family.total.At d) :
    (downstairsChange chart f).value.apply ((chart.read X).value.apply point) =
      (chart.read Y).value.apply ((upper.change f).value.apply point) :=
  invariant.change f (choose_reads chart X ((chart.read X).value.apply point))

/-- The strict downstairs family action is constructed from the
    upstairs action, not supplied by the caller. -/
def original : Endpoint A where
  family := families
  change := downstairsChange chart
  map_id X := by
    apply Map.equal_of_apply_eq
    intro d point
    let picked := (choose chart X).apply point
    exact (congrArg (fun map : Map (upper.family X).family.total (upper.family X).family.total =>
      (chart.read X).value.apply (map.apply picked)) (upper.map_id X)).trans (choose_reads chart X point)
  map_comp {X Y Z} f g := Map.equal_of_apply_eq fun point => by
    let picked := (choose chart X).apply point
    exact (congrArg (fun map => (chart.read Z).value.apply (map.apply picked)) (upper.map_comp f g)).trans
      (change_reads chart moves invariant g ((upper.change f).value.apply picked)).symm

private def downstairsLine {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    Map (families (P.paths f).apex).family.total (paths (families Y).family.total) :=
  (choose chart (P.paths f).apex).thenMap ((moves.value f).thenMap (applyPaths (chart.read Y).value))

include invariant in
private theorem line_reads {X Y : P.models.Obj} (f : P.models.Hom X Y) {d : Nat}
    (point : (upper.family (P.paths f).apex).family.total.At d) :
    (downstairsLine chart moves f).apply ((chart.read (P.paths f).apex).value.apply point) =
      (chart.read Y).value.apply ((moves.value f).apply point) :=
  invariant.motion f (choose_reads chart (P.paths f).apex ((chart.read (P.paths f).apex).value.apply point))

/-- Descend the actual upstairs chosen trajectories by the same
    argument choice, with independence checked on whole lines. -/
def originalMotion : Motions (original chart moves invariant) where
  value := downstairsLine chart moves
  projects {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let U := (P.paths f).apex
    let picked := (choose chart U).apply point
    exact ((chart.read Y).over ((moves.value f).apply picked)).trans
      ((congrArg (resolution.toArgument.map Y).apply
        (congrArg (fun map => map.apply picked) (moves.projects f))).trans
        ((congrArg (fun map => map.apply ((upper.family U).family.projection.apply picked))
          (resolution.toArgument.preserves f)).symm.trans
          ((congrArg (A.motion f).apply ((chart.read U).over picked)).symm.trans
            (congrArg (fun value => (A.motion f).apply ((families U).family.projection.apply value))
              (choose_reads chart U point)))))
  lower {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let picked := (choose chart (P.paths f).apex).apply point
    exact (((chart.read Y).value.natural ((moves.value f).apply picked) (CubeSub.close false)).trans
      (congrArg (fun map => (chart.read Y).value.apply (map.apply picked)) (moves.lower f))).trans
        (change_reads chart moves invariant f ((upper.change (P.paths f).left).value.apply picked)).symm
  upper {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let picked := (choose chart (P.paths f).apex).apply point
    exact ((chart.read Y).value.natural ((moves.value f).apply picked) (CubeSub.close true)).trans
      (congrArg (fun map => (chart.read Y).value.apply (map.apply picked)) (moves.upper f))
  graph {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let picked := (choose chart X).apply point
    exact (line_reads chart moves invariant f ((upper.change (P.paths f).graph).value.apply picked)).trans
      ((congrArg (fun map => (chart.read Y).value.apply (map.apply picked)) (moves.graph f)).trans
        ((chart.read Y).value.natural ((upper.change f).value.apply picked) CubeSub.weaken).symm)

/-- The same upstairs displayed family gives the actual Cartesian
    whole-motion chart into the reconstructed endpoint. -/
def comparison : Comparison resolution.toArgument (originalMotion chart moves invariant) moves where
  read := ⟨fun X => (chart.read X).value,
    fun f => Map.equal_of_apply_eq (change_reads chart moves invariant f),
    fun f => Map.equal_of_apply_eq (line_reads chart moves invariant f)⟩
  cartesian := ⟨Morphism.ext (funext fun X => Map.equal_of_apply_eq (chart.read X).over), chart.lifts⟩

end Reconstruct

section Localized

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureNativeLocalizedEndpointCertificateReplay (Geometry)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawTerm} (point : SignatureNativeLocalizedDecodedPoint.Checked host site written)

abbrev writtenFamily (X : P.models.Obj) := Russell.decodeFibrant ((site.chart X).thenMap point.code.name)

/-- Compare the actual localized classifiers over equal original
    arguments, at all cube degrees. This condition uses no guessed
    original endpoint and no full terminal-program argument. -/
abbrev ClassifiersConstant :=
  ∀ (X : P.models.Obj) {d : Nat} {a b : (point.resolution.arity.space X).At d},
    (point.resolution.toArgument.map X).apply a = (point.resolution.toArgument.map X).apply b →
      (point.endpoint.family X).classify.apply a = (point.endpoint.family X).classify.apply b

private theorem selected_names (X : P.models.Obj) :
    (point.select X).thenMap (point.endpoint.family X).classify = (site.chart X).thenMap point.code.name :=
  (classify_reindex _ _).symm.trans ((congrArg Fibrant.classify (point.decodes X)).trans (Russell.classify_decodeFibrant _))

theorem classifier_reads (stable : ClassifiersConstant point) (X : P.models.Obj) :
    (point.endpoint.family X).classify = (point.resolution.toArgument.map X).thenMap ((site.chart X).thenMap point.code.name) := by
  apply Map.equal_of_apply_eq
  intro d p
  let base := (point.resolution.toArgument.map X).apply p
  exact (stable X (congrArg (fun map => map.apply base) (point.selects X)).symm).trans
    (congrArg (fun map => map.apply base) (selected_names point X))

private theorem family_exact (stable : ClassifiersConstant point) (X : P.models.Obj) :
    (writtenFamily point X).reindex (point.resolution.toArgument.map X) = point.endpoint.family X := by
  exact (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg Russell.decodeFibrant (classifier_reads point stable X).symm).trans
      (Russell.decodeFibrant_classify _))

/-- A strict classifier comparison gives the actual Cartesian chart
    for the original chosen written families, including their Kan
    operations. -/
def writtenChart (stable : ClassifiersConstant point) :
    FamilyChart point.resolution (writtenFamily point) point.endpoint where
  read X := (writtenFamily point X).family.realizedMap (point.resolution.toArgument.map X)
    (congrArg Fibrant.family (family_exact point stable X))
  lifts X := (writtenFamily point X).family.realizedLift (point.resolution.toArgument.map X)
    (congrArg Fibrant.family (family_exact point stable X))

variable (stable : ClassifiersConstant point)
  (invariant : Invariant (writtenChart point stable) point.motion)

/-- Construct the complete original geometry from the actual written
    classifiers and invariant displayed arrow and path readings.
    The upstairs point supplies its own original naming certificate. -/
def geometry : Geometry point where
  endpoint := original (writtenChart point stable) point.motion invariant
  motion := originalMotion (writtenChart point stable) point.motion invariant
  comparison := comparison (writtenChart point stable) point.motion invariant
  selected X := point.decodes X

/-- No original endpoint, original certificate, or descending strict
    terminal argument is supplied to this named-code operand reader. -/
def operand : SignatureNativeRawComputedJInstallation.Checked host site written :=
  SignatureNativeLocalizedEndpointCertificateReplay.operand (geometry point stable invariant)

theorem operand_reads :
    (operand point stable invariant).1.tree.evaluate.endpoint =
      original (writtenChart point stable) point.motion invariant :=
  SignatureNativeLocalizedEndpointCertificateReplay.operand_endpoint (geometry point stable invariant)

theorem operand_motion :
    HEq ((operand point stable invariant).1.tree.motions (operand point stable invariant).1.leaves)
      (originalMotion (writtenChart point stable) point.motion invariant) :=
  SignatureNativeLocalizedEndpointCertificateReplay.operand_motion (geometry point stable invariant)

theorem operand_code : (operand point stable invariant).1.tree.evaluate.code = point.code := rfl

/-- Run the whole-family test on the actual localized point. Only the
    upstairs classifier and two kinds of payload readings are tested. -/
def check : Option (SignatureNativeRawComputedJInstallation.Checked host site written) := by
  classical
  exact if tests : ∃ stable : ClassifiersConstant point, Invariant (writtenChart point stable) point.motion then
    some (operand point (Classical.choose tests) (Classical.choose_spec tests))
  else none

theorem check_exact :
    (check point).isSome ↔ ∃ stable : ClassifiersConstant point, Invariant (writtenChart point stable) point.motion := by
  classical
  unfold check
  split <;> simp_all

end Localized

section Installed

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeInstalledUniverseSpines (Functions Operands)
open SignatureNativeCommonArgumentSpine (Cut)
open SignatureNativeCodeJSpineArguments (Spine readOriginal)
open SignatureNativeBatchedCodeJApplication (Prepare plan shared payload)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source : RawTerm} (selection : Selection site)

/-- Retain the selected section from the original installed read,
    before installation forgets it in the resolved declaration packet. -/
def asPoint (found : SignatureNativeResolvedInstalledCode.Read (host := host) selection source) :
    SignatureNativeLocalizedDecodedPoint.Checked host site source :=
  SignatureNativeLocalizedPointSelection.checked selection found.native.endpoint found.native.motion
    found.native.certificate found.checked found.observes

variable (functions : Functions host site) (operands : Operands host site)
  (arguments : List (Cut selection.resolution.toArgument))

/-- Inspect the actual computed endpoint from the original installed
    reader. This test does not depend on strict descent of its terminal
    argument map. -/
def readOperand (source : RawTerm) : Option (SignatureNativeRawComputedJInstallation.Checked host site source) :=
  (SignatureNativeResolvedInstalledCode.readWithCuts selection functions operands source arguments).bind
    fun found => check (asPoint selection found)

theorem readOperand_replays {found : SignatureNativeResolvedInstalledCode.Read (host := host) selection source}
    (actual : SignatureNativeResolvedInstalledCode.readWithCuts selection functions operands source arguments = some found) :
    readOperand selection functions operands arguments source = check (asPoint selection found) := by
  unfold readOperand
  rw [actual, Option.bind_some]

/-- Replay a genuine original batch of code-J arguments and test just
    the installed endpoint that was read on their common resolution. -/
def readBatched (prepare : Prepare host site) (functions : Functions host site) (operands : Operands host site)
    (source : RawTerm) : Option (SignatureNativeRawComputedJInstallation.Checked host site source) :=
  (readOriginal host scope source).bind fun spine =>
    let selected := plan prepare spine.plan
    if selected.components.isEmpty then none
    else readOperand (shared selected.components) functions operands (selected.cuts (payload selected.components)) source

private abbrev selectedPlan {source : RawTerm} (prepare : Prepare host site) (spine : Spine host scope source) :=
  plan prepare spine.plan

theorem readBatched_replays (prepare : Prepare host site) (functions : Functions host site)
    (operands : Operands host site) (spine : Spine host scope source)
    (checked : readOriginal host scope source = some spine)
    (nonempty : (selectedPlan prepare spine).components.isEmpty = false)
    {found : SignatureNativeResolvedInstalledCode.Read (host := host) (shared (selectedPlan prepare spine).components) source}
    (actual : SignatureNativeResolvedInstalledCode.readWithCuts (shared (selectedPlan prepare spine).components)
      functions operands source ((selectedPlan prepare spine).cuts (payload (selectedPlan prepare spine).components)) = some found) :
    readBatched prepare functions operands source = check (asPoint (shared (selectedPlan prepare spine).components) found) := by
  simp only [readBatched, checked, Option.bind_some, nonempty, Bool.false_eq_true, ite_false]
  exact readOperand_replays _ _ _ _ actual

end Installed

section Runtime

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawMemberSlotIdentityCompiler (State readMemberAtState)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (choices : Choices B host) (converts : ConversionReplay host.identity host.identity)
  (external : Kernel host host Admits) (applications : ApplicationReads host host Admits)
  (identity : ∀ base : Context.{u}, Admits (Map.identityMap base)) (state : State host site)

/-- Run the original prepared-J tables at a reached native state, using
    full endpoint descent in place of terminal-argument descent. -/
def readAtState (source : RawTerm) : Option (SignatureNativeRawComputedJInstallation.Checked host site source) :=
  readBatched (SignatureNativeBatchedComputedIdentity.prepare choices converts external applications identity state)
    state.universeSpines (readMemberAtState choices converts external applications state) source

end Runtime

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedEndpointReconstruction
