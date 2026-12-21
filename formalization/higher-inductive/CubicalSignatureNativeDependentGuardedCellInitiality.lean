import CubicalSignatureNativeGuardedAttachmentCandidates
import CubicalSignatureNativePrefixCartesianEndpoints
import CubicalSignatureNativePrefixEndpointMotionSubstitution
import CubicalSignatureNativePrefixCompatibleUniformity
import CubicalSignatureNativeRawTorusInitiality
import CubicalSignatureNativeVariableArityCellInitiality
import CubicalSignatureNativePrefixLexicalSites
import CubicalSignatureLexicalChartReindex

namespace NatCubical.Glue.Sections.SignatureNativeDependentGuardedCellInitiality

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism external totals)
open SignatureNativePrefixArityLimits (product productProjection)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativeClockEndpoints (readSign readSign_end)
open RelativeMapHomotopy (endPosition)
open SignatureNativePointedRoofs (Model)
open SignatureNativePrefixExternalEndpointArguments (fixed)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions reindexMotions_reads)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixCartesianEndpoints (fixedReindex)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativeGuardedAttachmentCandidates (attachment localizedInitial small)
open SignatureNativePrefixGuardedCellAttachment (oldLeg newLeg old_meets_new)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeVariableArityCellInitiality (totalSmall)
open SignatureNativeRawTorusInitiality (clockSmall)
open SignatureNativePrefixCompatibleUniformity (productUniform)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeSmallAttachmentHomotopy (Localized)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection
open BrownDenominators (UniformFillers)
open BrownMappingPaths (constant constant_endpoint)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureSurface (Term MemberAt)
open SignatureNativePrefixLexicalSites (Site)
open SignatureLexicalChartReindex (observeMember)

universe u
noncomputable section

variable {B : Context.{u}} (P : Prefix B)

inductive Part : Type u where
  | argument
  | clock

def parts : Part.{u} → Shape P.paths
  | .argument => totals P.paths
  | .clock => external P.paths Clock

abbrev arity : Shape P.paths := product (parts P)
abbrev profile : Morphism (arity P) (external P.paths Clock.{u}) := productProjection (parts P) .clock

def name {X : P.models.Obj} {d : Nat} (point : ((totals P.paths).space X).At d)
    (clock : Clock.{u}.At d) : ((arity P).space X).At d
  | .argument => point
  | .clock => clock

variable (seed : Model Clock.{u})

abbrev entry := reindex (fixed seed.family) (profile P)

private def fixedMotion : Motions (fixed (P := P.paths) seed.family) where
  value _ := constant seed.family.family.total
  projects _ := Map.equal_of_apply_eq fun point => (seed.family.family.projection.natural point CubeSub.weaken).symm
  lower _ := constant_endpoint seed.family.family.total false
  upper _ := constant_endpoint seed.family.family.total true
  graph _ := rfl

abbrev motions := reindexMotions (fixed seed.family) (profile P) (fixedMotion P seed)

variable (X : P.models.Obj)

private abbrev lexical := (includeFamily (fixed seed.family) (profile P) X).value
private abbrev assemble := seed.family.family.reindexLift ((profile P).map X)

private def sectionValue : Map ((arity P).space X) ((entry P seed).family X).family.total :=
  liftMap (assemble P seed X) (Map.identityMap _) (((profile P).map X).thenMap seed.point)
    (fun point => seed.sectionAt ((profile P).map X |>.apply point))

private theorem section_base :
    (sectionValue P seed X).thenMap ((entry P seed).family X).family.projection = Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => (assemble P seed X).lift_parameter _ _
    (seed.sectionAt ((profile P).map X |>.apply point))

private theorem section_payload :
    (sectionValue P seed X).thenMap (lexical P seed X) = ((profile P).map X).thenMap seed.point :=
  Map.equal_of_apply_eq fun point => (assemble P seed X).lift_value _ _
    (seed.sectionAt ((profile P).map X |>.apply point))

/-- The old pointed display supplies the selected earlier value in
    the fibre named by the actual external coordinate. -/
def retained : Morphism (arity P) (total (entry P seed) (motions P seed)) where
  map := sectionValue P seed
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let value := (sectionValue P seed X).apply point
    apply (assemble P seed Y).ext
    · exact ((entry P seed).change f).over value |>.trans
        ((congrArg ((arity P).change f).apply (congrArg (fun map => map.apply point) (section_base P seed X))).trans
          (congrArg (fun map => map.apply (((arity P).change f).apply point)) (section_base P seed Y)).symm)
    · exact (congrArg (fun map => map.apply value) (change_reads (fixed seed.family) (profile P) f)).trans
        ((congrArg (fun map => map.apply point) (section_payload P seed X)).trans
          ((congrArg (fun map => seed.point.apply (map.apply point)) ((profile P).natural f)).trans
            (congrArg (fun map => map.apply (((arity P).change f).apply point)) (section_payload P seed Y)).symm))
  preserves {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let chosen := (sectionValue P seed (P.paths f).apex).apply point
    let path := (arity P).motion f |>.apply point
    apply (assemble P seed Y).ext
    · exact (congrArg (fun map => map.apply chosen) ((motions P seed).projects f)).trans
        ((congrArg ((arity P).motion f).apply (congrArg (fun map => map.apply point) (section_base P seed (P.paths f).apex))).trans
          (congrArg (fun map => map.apply path) (section_base P seed Y)).symm)
    · have reads := congrArg (fun map => map.apply chosen)
        (reindexMotions_reads (fixed seed.family) (profile P) (fixedMotion P seed) f)
      have before := congrArg (fun map => map.apply point) (section_payload P seed (P.paths f).apex)
      have after := congrArg (fun map => map.apply path) (section_payload P seed Y)
      have sameParameter := congrArg (fun map => map.apply point) ((profile P).preserves f)
      refine reads.trans ?_
      change seed.family.family.total.restrict ((lexical P seed (P.paths f).apex).apply chosen) CubeSub.weaken =
        (lexical P seed Y).apply ((sectionValue P seed Y).apply path)
      exact (congrArg (fun item => seed.family.family.total.restrict item CubeSub.weaken) before).trans
        ((seed.point.natural ((profile P).map (P.paths f).apex |>.apply point) CubeSub.weaken).trans
          ((congrArg seed.point.apply sameParameter).trans after.symm))


/-- At the original lower clock guard, extend the chosen earlier
    member in its dependent fibre. At each other profile the cell
    is a separate raw generator. -/
def rule : Rule (entry P seed) (motions P seed) where
  profile := Clock
  input := arity P
  parameter := profile P
  face := single false
  result := Morphism.id _
  boundary := (guardInclusion (arity P) (profile P) (single false)).thenMap (retained P seed)
  describes := Morphism.ext (funext fun X =>
    congrArg (guardInclusion (arity P) (profile P) (single false) |>.map X).thenMap (section_base P seed X))

section Source

def sourceCode : Term Clock.{u} russellUniverse.{u} := Term.named seed.family.classify

private abbrev universalPoint := seed.point.thenMap (Russell.classifyTotal seed.family).value

private theorem universalPoint_at {d : Nat} (point : Clock.{u}.At d) :
    ((universalPoint seed).apply point).1 = (sourceCode seed).name.apply point :=
  ((Russell.classifyTotal seed.family).over (seed.point.apply point)).trans
    (congrArg (sourceCode seed).name.apply (seed.sectionAt point))

private def sourceSelection : Map Clock.{u} (Russell.decodeFibrant (sourceCode seed).name).family.total :=
  liftMap (Russell.decoded.reindexLift (sourceCode seed).name)
    (Map.identityMap _) (universalPoint seed) (universalPoint_at seed)

def sourceMember : MemberAt (sourceCode seed).name where
  term := Term.named (sourceSelection seed)
  atParameter point := (Russell.decoded.reindexLift (sourceCode seed).name).lift_parameter _ _ (universalPoint_at seed point)

theorem sourceMember_reads : observeMember (sourceMember seed) = universalPoint seed :=
  Map.equal_of_apply_eq fun point =>
    (Russell.decoded.reindexLift (sourceCode seed).name).lift_value _ _ (universalPoint_at seed point)

/-- The opened lexical scope holds the actual earlier code and its earlier point. -/
def sourceScope : Scope.{u} :=
  ⟨Clock, Clock, Map.identityMap _, [.core (.member (sourceCode seed).name (sourceMember seed)),
    .core (.code (sourceCode seed))]⟩

def site : Site P.paths (sourceScope seed) where
  input := arity P
  generated := .products (parts P) fun
    | .argument => .total
    | .clock => .fixed Clock
  parameter := profile P
  chart := (profile P).map
  over _ := rfl

theorem checkedResult (host : Host.{u}) :
    RawType.elaborate host (sourceScope seed) (.decode (.variable 1)) = some (.decoded (sourceCode seed)) := rfl

theorem checkedBoundary (host : Host.{u}) :
    RawTerm.elaborate host (sourceScope seed) (.variable 0) =
      some (.core (.member (sourceCode seed).name (sourceMember seed))) := rfl

/-- Decoding the written result at the actual moving site gives the
    literal old family, including its chosen composition. -/
theorem result_reads (X : P.models.Obj) :
    Russell.decodeFibrant (((site P seed).chart X).thenMap (sourceCode seed).name) = (entry P seed).family X :=
  (Russell.decodeFibrant_reindex (sourceCode seed).name ((site P seed).chart X)).symm.trans
    (congrArg (fun family => family.reindex ((site P seed).chart X)) (Russell.decodeFibrant_classify seed.family))

/-- The actual guarded attachment names the checked member in the
    universal decoded family at every original guarded probe. -/
theorem boundary_reads (X : P.models.Obj) :
    (((rule P seed).boundary.map X).thenMap (lexical P seed X)).thenMap (Russell.classifyTotal seed.family).value =
      ((rule P seed).includeGuard.map X).thenMap (((site P seed).chart X).thenMap (observeMember (sourceMember seed))) := by
  apply Map.equal_of_apply_eq
  intro d point
  let value := ((rule P seed).includeGuard.map X).apply point
  exact (congrArg (fun map => (Russell.classifyTotal seed.family).value.apply (map.apply value))
    (section_payload P seed X)).trans
      (congrArg (fun map => map.apply (((site P seed).chart X).apply value)) (sourceMember_reads seed).symm)

end Source

variable {X Y : P.models.Obj} (f : P.models.Hom X Y)

def inputCartesian :
    TotalPullback ((arity P).change f) (Map.identityMap _) (Map.identityMap _) ((arity P).change f) where
  square := rfl
  unpack := (Map.identityMap _).pullbackProjection ((arity P).change f)
  unpack_left := rfl
  unpack_right := Map.equal_of_apply_eq fun point => point.property.symm
  unpack_pair _ := rfl

private abbrev seedLift := fixedReindex (profile P) seed.family f

def seedCartesian :
    TotalPullback ((arity P).change f) ((entry P seed).family Y).family.projection
      ((entry P seed).family X).family.projection ((entry P seed).change f).value where
  square := (Map.equal_of_apply_eq ((entry P seed).change f).over).symm
  unpack := liftMap (seedLift P seed f)
    (((entry P seed).family Y).family.projection.pullbackProjection ((arity P).change f))
    (((entry P seed).family Y).family.projection.pullbackForget ((arity P).change f))
    (fun point => point.property)
  unpack_left := Map.equal_of_apply_eq fun point => (seedLift P seed f).lift_parameter point.val.1 point.val.2 point.property
  unpack_right := Map.equal_of_apply_eq fun point => (seedLift P seed f).lift_value point.val.1 point.val.2 point.property
  unpack_pair point := (seedLift P seed f).ext
    ((seedLift P seed f).lift_parameter point.1 (((entry P seed).change f).value.apply point) (((entry P seed).change f).over point))
    ((seedLift P seed f).lift_value point.1 (((entry P seed).change f).value.apply point) (((entry P seed).change f).over point))

def resultKan (marked : P.Marked f) :
    Kan Cofibrations.original ((arity P).change f) := by
  let parts := parts P
  have uniform : ∀ j, UniformFillers (over := (parts j).change f) Cofibrations.original := by
    intro j
    cases j with
    | argument => exact Classical.choice (SignatureNativeDependentSorts.Marked.total (P.coreMarked marked))
    | clock => exact UniformFillers.identity Clock Cofibrations.original
  exact (productUniform parts f uniform).kan

theorem aritySmall (baseSmall : Small.{u} B) (X : P.models.Obj) : Small.{u} ((arity P).space X) := by
  intro d
  let pair : ((totals P.paths).space X).At d × Clock.{u}.At d → ((arity P).space X).At d :=
    fun point => name P point.1 point.2
  apply SmallAt.of_surjective pair ?_ ((totalSmall P baseSmall X d).product (clockSmall d))
  intro value
  refine ⟨(value Part.argument, value Part.clock), ?_⟩
  funext side
  cases side <;> rfl

variable (baseSmall : Small.{u} B)

private abbrev smallSeed (X : P.models.Obj) :=
  displayedSmall ((entry P seed).family X).family (aritySmall P baseSmall X)

/-- Localized initiality for the original moving signed-guard
    pushout. All matching-lift hypotheses follow from the earlier
    native marks and the fixed pointed result chart. -/
def initial {start : P.models.Obj}
    (earlier : Initial (D := Localization.category (D := P.models) P.Marked) start) :
    Initial (D := Localized (attachment (rule P seed)))
      (candidate (aritySmall P baseSmall)
        (small (rule P seed) (smallSeed P seed baseSmall start) (aritySmall P baseSmall start))) :=
  localizedInitial (rule P seed) (aritySmall P baseSmall)
    (smallSeed P seed baseSmall) (aritySmall P baseSmall) earlier
    (resultKan P) (fun f _ => inputCartesian P f) (fun f _ => seedCartesian P seed f)

section SignedReads

variable {X : P.models.Obj} {d : Nat} (point : ((totals P.paths).space X).At d)

abbrev endpoint (side : Bool) : ((arity P).space X).At d := name P point ⟨endPosition side⟩

/-- At the lower signed parameter the raw cell is the original
    retained member, literally in the guarded pushout. -/
theorem lower_identified :
    (oldLeg (rule P seed) X).apply ((sectionValue P seed X).apply (endpoint P point false)) =
      (newLeg (rule P seed) X).apply (endpoint P point false) := by
  let piece : (((rule P seed).guard).space X).At d :=
    ⟨endpoint P point false, (single_holds.{u} false (((profile P).map X).apply (endpoint P point false))).mpr rfl⟩
  exact congrArg (fun map => map.apply piece)
    (SignatureNativePrefixCellAttachment.glue ((rule P seed).includeGuard.map X) ((rule P seed).boundary.map X))

/-- At the upper signed parameter the new raw cell is separate from
    every member of the earlier chosen family. -/
theorem upper_separate (value : ((entry P seed).family X).family.total.At d) :
    (oldLeg (rule P seed) X).apply value ≠ (newLeg (rule P seed) X).apply (endpoint P point true) := by
  intro same
  obtain ⟨probe, onInput, _⟩ :=
    (old_meets_new (rule P seed) X value (endpoint P point true)).mp same
  have particular := (single_holds false (((profile P).map X).apply probe.val)).mp probe.property
  have impossible : endPosition (e := d) true = endPosition (e := d) false :=
    (congrArg (fun item => ((profile P).map X).apply item |>.down) onInput).symm.trans particular
  exact Bool.noConfusion ((readSign_end true).symm.trans ((congrArg readSign impossible).trans (readSign_end false)))

end SignedReads

end
end NatCubical.Glue.Sections.SignatureNativeDependentGuardedCellInitiality
