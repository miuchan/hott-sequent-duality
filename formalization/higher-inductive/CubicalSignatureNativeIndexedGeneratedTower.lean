import CubicalSignatureNativeGeneratedCompiledTower
import CubicalSignatureNativeIndexedCompiledTower
import CubicalSignatureNativeIndexedSupportedCompletion
import CubicalSignatureNativeOrdinalCompletionComparison

namespace NatCubical.Glue.Sections.SignatureNativeIndexedGeneratedTower

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixResolutionDescent (Guard Cover enter)
open SignatureNativePrefixRecursiveCellTower (Algebra Endofunctor Move Preserves)
open SignatureNativePrefixRecursiveCellTower.Ordinal
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeRawAritySmallSupport (Supported)
open SignatureNativeGeneratedCompiledTower (ArityChart guardIso)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawBoundary seedLeg)
open SignatureNativeIndexedCompiledRules (joined)
open SignatureNativeIndexedCompiledTower (chart originalCell)
open SignatureNativeIndexedAlgebraMapSpaces (component)
open SignatureNativeIndexedGuardedOperations (signature)
open SignatureNativeIndexedSupportedCompletion (SupportedRule)
open SignatureNativeOrdinalCompletionComparison (Completion)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open PrincipalMatching (SortCategory OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u v x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion) (X : C.Obj)

/-- A generated raw arity for an actual compiled constructor, over its
    original result and parameter, with its original guarded boundary. -/
structure GeneratedRule where
  input : Endofunctor (D.space X)
  arity : Generated input
  parameter : Parameter input rule.profile
  chart : ArityChart rule X parameter
  boundary : ∀ T, Move ((guard input parameter rule.face).obj T) T
  natural : ∀ {T U} (f : Move T U),
    ((guard input parameter rule.face).map f).val.thenMap (boundary U).val = (boundary T).val.thenMap f.val
  reads : (rawBoundary rule X).val = (guardIso rule X parameter chart).forward.thenMap
    (boundary (rawSeed (entry := entry) X)).val

namespace GeneratedRule

variable {rule X} (spec : GeneratedRule rule X)

abbrev theory := SignatureNativeGeneratedCompiledTower.theory rule X spec.parameter spec.arity spec.boundary spec.natural

def firstChart : FirstStageChart rule X spec.theory :=
  SignatureNativeGeneratedCompiledTower.firstChart rule X spec.parameter spec.chart spec.arity spec.boundary spec.natural spec.reads

def supportedRule {Support : Type u} (supported : Supported Support spec.arity) : SupportedRule Support spec.theory :=
  ⟨spec.arity, spec.arity.restrict spec.parameter rule.face, supported, supported⟩

/-- Check the raw boundary on the original covered faces. The guard
    chart itself is derived from the original parameter comparison. -/
def fromFaces {F : Endofunctor (D.space X)} (arity : Generated F) (parameter : Parameter F rule.profile)
    (chart : ArityChart rule X parameter) (boundary : ∀ T, Move ((guard F parameter rule.face).obj T) T)
    (natural : ∀ {T U} (f : Move T U),
      ((guard F parameter rule.face).map f).val.thenMap (boundary U).val = (boundary T).val.thenMap f.val)
    {I : Type v} {faces : I → Guard rule.profile} (cover : Cover rule.face faces)
    (reads : ∀ i, ((enter rule.parameter cover i).map X).thenMap (rawBoundary rule X).val =
      ((enter rule.parameter cover i).map X).thenMap ((guardIso rule X parameter chart).forward.thenMap
        (boundary (rawSeed (entry := entry) X)).val)) : GeneratedRule rule X :=
  ⟨F, arity, parameter, chart, boundary, natural,
    SignatureNativeGeneratedCompiledTower.boundary_of_faces rule X parameter chart boundary cover reads⟩

end GeneratedRule

section Indexed

variable {I : Type (u+1)} {X} (rules : I → Rule entry motion)
  (specs : ∀ i, GeneratedRule (rules i) X)

abbrev theories := fun i => (specs i).theory
abbrev charts := fun i => (specs i).firstChart
abbrev compiledChart := chart rules X (theories rules specs) (charts rules specs)

abbrev history {O : OrdinalShape.{u}} (start : O.Index) :=
  SignatureNativeIndexedCompiledTower.history (O := O) rules X (theories rules specs) (charts rules specs) start

/-- Assemble the actual mixed history using support on the one chosen
    ordinal. At each cut each generated rule sees the whole mixed carrier. -/
def completion {O : OrdinalShape.{u}} (start : O.Index) (later : ∀ i, ∃ j, O.before i j)
    (bounded : ∀ i, (specs i).arity.Bounds (O.directed start)) : (history rules specs start).Complete :=
  SignatureNativeIndexedSupportedCompletion.completionAt (theories rules specs)
    (compiledChart rules specs).stage start later
    (fun i => (specs i).arity) (fun i => (specs i).arity.restrict (specs i).parameter (rules i).face) bounded bounded

variable {Support : Type u} (supported : ∀ i, Supported Support (specs i).arity)

/-- One common support for the actual generalized probes of each rule
    supplies both input and guard continuity on the mixed ordinal. -/
def supportedCompletion : (history rules specs (PrincipalMatching.SupportOrdinal.start Support)).Complete :=
  SignatureNativeIndexedSupportedCompletion.completion (theories rules specs)
    (compiledChart rules specs).stage (fun i => (specs i).supportedRule (supported i))

def completedStage : Completion (compiledChart rules specs).stage where
  order := PrincipalMatching.SupportOrdinal.shape Support
  start := PrincipalMatching.SupportOrdinal.start Support
  least := PrincipalMatching.SupportOrdinal.least
  final := supportedCompletion rules specs supported

section ChangeSupport

variable {OtherSupport : Type u} (other : ∀ i, Supported OtherSupport (specs i).arity)

/-- Choosing different valid support codes changes the completed carrier
    by the canonical isomorphism under the entire original attachment. -/
def compareSupportIso := (completedStage rules specs supported).iso (completedStage rules specs other)

theorem compareSupport_preserves :
    Preserves (signature (theories rules specs)) (supportedCompletion rules specs supported).algebra
      (supportedCompletion rules specs other).algebra
      ((completedStage rules specs supported).compare (completedStage rules specs other)) :=
  (completedStage rules specs supported).compare_preserves (completedStage rules specs other)

theorem compareSupport_attachment :
    ((compiledChart rules specs).attachmentUnit (PrincipalMatching.SupportOrdinal.least (Support := Support))
      (supportedCompletion rules specs supported)).val.thenMap (compareSupportIso rules specs supported other).forward =
      ((compiledChart rules specs).attachmentUnit (PrincipalMatching.SupportOrdinal.least (Support := OtherSupport))
        (supportedCompletion rules specs other)).val :=
  congrArg (compiledChart rules specs).enter.val.thenMap
    ((completedStage rules specs supported).compare_after (completedStage rules specs other))

theorem compareSupport_label (i : I) :
    ((originalCell rules X i).val.thenMap
      ((compiledChart rules specs).attachmentUnit (PrincipalMatching.SupportOrdinal.least (Support := Support))
        (supportedCompletion rules specs supported)).val).thenMap (compareSupportIso rules specs supported other).forward =
      (originalCell rules X i).val.thenMap
        ((compiledChart rules specs).attachmentUnit (PrincipalMatching.SupportOrdinal.least (Support := OtherSupport))
          (supportedCompletion rules specs other)).val :=
  congrArg (originalCell rules X i).val.thenMap (compareSupport_attachment rules specs supported other)

end ChangeSupport

variable (actions : ∀ i, GuardedAction (theories rules specs i))
  (target : Algebra (signature (theories rules specs)))

/-- The completed generated rules retain the full cubical mapping
    comparison with the single original labelled attachment. -/
def mappingIso := SignatureNativeIndexedCompiledTower.mappingIso rules X (theories rules specs) (charts rules specs)
  actions (PrincipalMatching.SupportOrdinal.least (Support := Support)) (supportedCompletion rules specs supported) target

theorem unit_seed :
    (seedLeg (joined rules) X).thenDo ((compiledChart rules specs).attachmentUnit
      (PrincipalMatching.SupportOrdinal.least (Support := Support)) (supportedCompletion rules specs supported)) =
      (compiledChart rules specs).seedUnit
        (PrincipalMatching.SupportOrdinal.least (Support := Support)) (supportedCompletion rules specs supported) :=
  SignatureNativeIndexedCompiledTower.unit_seed rules X (theories rules specs)
    (charts rules specs) (PrincipalMatching.SupportOrdinal.least (Support := Support))
    (supportedCompletion rules specs supported)

/-- The completed unit reads the actual original operation at every
    original labelled cell of the compiled source. -/
theorem unit_at_label (i : I) :
    (originalCell rules X i).thenDo ((compiledChart rules specs).attachmentUnit
      (PrincipalMatching.SupportOrdinal.least (Support := Support)) (supportedCompletion rules specs supported)) =
      ((charts rules specs) i).cellMove.thenDo
        ((component (theories rules specs) (supportedCompletion rules specs supported).algebra i).evaluate
          ((compiledChart rules specs).seedUnit
            (PrincipalMatching.SupportOrdinal.least (Support := Support)) (supportedCompletion rules specs supported))) :=
  SignatureNativeIndexedCompiledTower.unit_at_label rules X (theories rules specs)
    (charts rules specs) (PrincipalMatching.SupportOrdinal.least (Support := Support))
    (supportedCompletion rules specs supported) i

end Indexed
end
end NatCubical.Glue.Sections.SignatureNativeIndexedGeneratedTower
