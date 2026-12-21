import CubicalSignatureNativeCompiledBoundaryComparison
import CubicalSignatureNativeTorusProjectionCorner
import CubicalSignatureNativePrefixExternalEndpointArguments
import CubicalSignatureKaposiKovacsDisplayedPathOverChange

namespace NatCubical.Glue.Sections.SignatureNativeCompiledBoundaryRefinementExample

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term MemberAt)
open SignatureNativeCheckedTorus (equalityHost prefixRead)
open SignatureNativeTorusCompositeSource (loopAnnotation composite)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixPaths (Paths)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureNativePrefixExternalEndpointArguments (fixed)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause ValueRead)
open SignatureNativePrefixResolutionDescent (Guard Cover)
open SignatureNativePrefixSignedClockSystems (ClockCube face face_holds faces_disjoint)
open SignatureNativeLexicalCechDescent (Checked)
open SignatureLexicalChartReindex (observeMember)
open SignatureKaposiKovacsDisplayedPathOverChange (classify_decoded)
open SignatureNativeTwoSpellingCech (Spelling)
open SignatureNativeCompiledBoundaryComparison (computed computed_rule_eq)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (constant constant_endpoint)

noncomputable section

universe u x y

section FixedSite

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} (P : Paths carrier) (scope : Scope.{u})

private def fixedSite : Site P scope where
  input := external P scope.total
  generated := .fixed _
  parameter := externalMap scope.parameters
  chart _ := Map.identityMap _
  over _ := rfl

private def fixedMotion (family : Fibrant.{u+1,u} scope.total) : Motions (fixed (P := P) family) where
  value _ := constant family.family.total
  projects _ := Map.equal_of_apply_eq fun point => (family.family.projection.natural point CubeSub.weaken).symm
  lower _ := constant_endpoint family.family.total false
  upper _ := constant_endpoint family.family.total true
  graph _ := rfl

private def fixedSection {code : Map scope.total russellUniverse.{u}}
    (wall : Guard scope.base) (member : MemberAt code) :
    Morphism (guardShape (fixedSite P scope).input (fixedSite P scope).parameter wall)
      (total (fixed (P := P) (Russell.decodeFibrant code)) (fixedMotion P scope (Russell.decodeFibrant code))) where
  map _ := ⟨fun point => member.term.name.apply point.val, fun point sub => member.term.name.natural point.val sub⟩
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun point => member.term.name.natural point.val CubeSub.weaken


end FixedSite

section FixedClause

variable {B : Context.{u}} (original : Prefix B) (scope : Scope.{u})

private def fixedTarget {host : Host.{u}} (written : RawTerm) (code : Term scope.total russellUniverse.{u})
    (checked : RawTerm.code host scope written = some code) :
    Target (fixed (P := original.paths) (Russell.decodeFibrant code.name)) host (fixedSite original.paths scope) written where
  code := code
  checked := checked
  index := Morphism.id _
  names _ := (Russell.classify_decodeFibrant code.name).symm

private def fixedRead {host : Host.{u}} {code : Map scope.total russellUniverse.{u}}
    (wall : Guard scope.base) {raw : RawTerm} (read : Checked host scope raw code) :
    ValueRead (fixedMotion original.paths scope (Russell.decodeFibrant code)) host (onFace (fixedSite original.paths scope) wall) raw where
  lexical := read.value
  checked := read.checked
  code := code
  member := read.member
  erased := read.erased
  native := fixedSection original.paths scope wall read.member
  observes X := congrArg ((fixedSection original.paths scope wall read.member).map X).thenMap (classify_decoded code).symm

private def fixedClause {host : Host.{u}} {written : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope written = some code) (reflexive : host.identity.converts code.name code.name)
    (wall : Guard scope.base) {raw : RawTerm} (read : Checked host scope raw code.name) :
    Clause (fixedTarget original scope written code checked) (fixedMotion original.paths scope (Russell.decodeFibrant code.name)) where
  face := wall
  written := raw
  read := fixedRead original scope wall read
  selected := read.member
  checked := by
    change host.atMember code read.value = some read.member
    unfold Host.atMember
    rw [read.erased]
    exact (host.identity.member_eq_some read.member read.member).mpr ⟨reflexive, rfl⟩
  atIndex := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => read.member.atParameter point.val)

end FixedClause

abbrev clocks := ClockCube.{0} 2
abbrev alpha := face (0 : Fin 2) false
abbrev beta := face (1 : Fin 2) true
abbrev full := alpha.union beta

private abbrev initial := Scope.empty clocks
private abbrev torus := prefixRead initial equalityHost
private abbrev evaluatedScope := SignatureNativeTorusProjectionCorner.scope torus
private abbrev old := Prefix.native clocks
private abbrev P : SignatureNativePrefixPaths.Paths old.carrier := fun f => old.paths f
private abbrev A := external P evaluatedScope.total
private abbrev name := torus.loopCode
private abbrev resultFamily := Russell.decodeFibrant name

/-- A fixed evaluated lexical site carries the actual torus context and
    its original external clock map. -/
def site : Site P evaluatedScope := fixedSite P evaluatedScope

def entry : Endpoint A := fixed resultFamily

def motion : Motions entry := fixedMotion P evaluatedScope resultFamily

private theorem checkedCode : RawTerm.code equalityHost evaluatedScope loopAnnotation = some (Term.named name) :=
  (SignatureNativeTorusProjectionCorner.retained torus).loopAnnotation_reads (fun _ => rfl)

/-- Both systems name the same actual decoded result of the originally
    written loop annotation type. -/
def target : Target entry equalityHost site loopAnnotation :=
  fixedTarget old evaluatedScope loopAnnotation (Term.named name) checkedCode

private def clause (wall : Guard clocks) {raw : RawTerm} (read : Checked equalityHost evaluatedScope raw name) :
    Clause target motion := fixedClause old evaluatedScope checkedCode rfl wall read

private def initialChecks := SignatureNativeTorusProjectionCorner.compare torus full (fun _ => rfl) false

abbrev firstRoot := composite false
abbrev secondRoot := SignatureNativeTorusProjectionCorner.applied torus false

/-- The coarse presentation writes one actual J for the whole union. -/
def coarse (_ : PUnit.{1}) : Clause target motion := clause full initialChecks.direct

/-- The other presentation checks two distinct signed faces and writes
    the genuine positive projection of J on its first face. -/
def fine : Bool → Clause target motion
  | false => clause alpha initialChecks.application
  | true => clause beta initialChecks.direct

private theorem coarseSpelling : ∀ i, Spelling (first := firstRoot) (next := secondRoot) (coarse i).written :=
  fun _ => .inl rfl

private theorem fineSpelling : ∀ i, Spelling (first := firstRoot) (next := secondRoot) (fine i).written
  | false => .inr rfl
  | true => .inl rfl

private theorem coarseCover : Cover full (fun i => (coarse i).face) :=
  ⟨fun _ => ⟨fun found => ⟨PUnit.unit, found⟩, fun ⟨_, found⟩ => found⟩⟩

private theorem fineCover : Cover full (fun i => (fine i).face) := ⟨fun _ => by
  constructor
  · rintro (left | right)
    · exact ⟨false, left⟩
    · exact ⟨true, right⟩
  · rintro ⟨i, found⟩
    cases i
    · exact .inl found
    · exact .inr found⟩

private abbrev normalize := SignatureNativeTorusProjectionCorner.normalize torus (fun _ => rfl) false

/-- Actual first native compile, with its own singleton guard system. -/
def coarseRule := SignatureNativeTwoSpellingCech.compile normalize coarse coarseSpelling full coarseCover

/-- Actual second native compile, with its own covering pair of guards. -/
def fineRule := SignatureNativeTwoSpellingCech.compile normalize fine fineSpelling full fineCover

theorem different_written : (coarse PUnit.unit).written ≠ (fine false).written :=
  (SignatureNativeTorusProjectionCorner.different_roots torus false).symm

private def cube (j k : Bool) : clocks.At 0 :=
  ⟨Quot.mk _ (Fin.cases (if j then .top else .bottom) (fun _ => if k then .top else .bottom))⟩

/-- The two subdivisions are genuine: neither signed constituent
    contains the other, and their mixed corner is inhabited. -/
theorem covers_differ : (∃ point : clocks.At 0, alpha.Holds point ∧ ¬ beta.Holds point) ∧
    (∃ point : clocks.At 0, beta.Holds point ∧ ¬ alpha.Holds point) ∧
    (∃ point : clocks.At 0, alpha.Holds point ∧ beta.Holds point) :=
  ⟨⟨cube false false, (face_holds (0 : Fin 2) false _).mpr rfl,
      fun wrong => faces_disjoint (1 : Fin 2) _ ((face_holds (1 : Fin 2) false _).mpr rfl) wrong⟩,
    ⟨cube true true, (face_holds (1 : Fin 2) true _).mpr rfl,
      fun wrong => faces_disjoint (0 : Fin 2) _ wrong ((face_holds (0 : Fin 2) true _).mpr rfl)⟩,
    ⟨cube false true, (face_holds (0 : Fin 2) false _).mpr rfl, (face_holds (1 : Fin 2) true _).mpr rfl⟩⟩

/-- The independent native rules are literally equal after the mixed
    corner rechecks, and hence have the exact same strict model category. -/
theorem rules_equal : coarseRule = fineRule :=
  computed_rule_eq normalize coarse fine coarseSpelling fineSpelling coarseCover fineCover

theorem models_equal : SignatureNativePrefixGuardedEndpoints.category coarseRule =
    SignatureNativePrefixGuardedEndpoints.category fineRule :=
  congrArg SignatureNativePrefixGuardedEndpoints.category rules_equal

end
end NatCubical.Glue.Sections.SignatureNativeCompiledBoundaryRefinementExample
