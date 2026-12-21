import CubicalSignatureNativePositiveCornerReduction
import CubicalSignatureNativeTorusCornerReplay
import CubicalSignatureNativeCheckedTorus
import CubicalSignatureNativeTwoSpellingCech

namespace NatCubical.Glue.Sections.SignatureNativeTorusProjectionCorner

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureLargeApplication (weakenTerm)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive loopIndex composite)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap scope_variable meet)
open SignatureNativeLexicalCechDescent (Checked)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureSymbolicProjectionApplications (positiveSection)
open SignatureNativePositiveCornerReduction (ProjectionRead reduce)

universe u

noncomputable section

variable {host : Host.{u}} {old : Scope.{u}} (before : PrefixRead host old)

private abbrev baseMap := Map.identityMap old.total
private abbrev loopCode := Term.named before.loopCode
private abbrev projection := positiveSection (baseMap (old := old)) (loopCode before)

/-- Install the actual native projection as an additional retained
    function. The four previously checked torus slots keep their indices. -/
def scope : Scope.{u} := { old with locals := old.locals ++ [(projection before).value] }

abbrev projectionSlot (_before : PrefixRead host old) : Nat := old.locals.length

private theorem oldValue {index : Nat} {value : Value old.total}
    (found : RawTerm.elaborate host old (.variable index) = some value) :
    RawTerm.elaborate host (scope before) (.variable index) = some value := by
  have present : old.locals[index]? = some value := found
  obtain ⟨bounded, _⟩ := List.getElem?_eq_some_iff.mp present
  exact (List.getElem?_append_left bounded).trans present

private theorem oldCore {slot : Nat} {found : Synthesized old.total}
    (read : (RawTerm.elaborate host old (.variable slot)).bind Value.eraseCore = some found) :
    (RawTerm.elaborate host (scope before) (.variable slot)).bind Value.eraseCore = some found := by
  obtain ⟨value, actual, erased⟩ := Option.bind_eq_some_iff.mp read
  exact Option.bind_eq_some_iff.mpr ⟨value, oldValue before actual, erased⟩

def retained : PrefixRead host (scope before) where
  domain := before.domain
  domainAt := code_iff_erase.mpr (oldCore before (code_iff_erase.mp before.domainAt))
  point := before.point
  pointAt := oldCore before before.pointAt
  loop := before.loop
  loopAt side := oldCore before (before.loopAt side)

private theorem projectionAt : RawTerm.elaborate host (scope before) (.variable (projectionSlot before)) =
    some (projection before).value := by
  change (old.locals ++ [(projection before).value])[old.locals.length]? = some (projection before).value
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private def originalFunction : ProjectionRead (scope := scope before) (X := old.total) (host := host)
    (baseMap (old := old)) (loopCode before) (.variable (projectionSlot before)) where
  function := (projection before).function
  over := (projection before).over
  checked := projectionAt before
  named := rfl

variable (face : CofibrantParameterFace Cofibrations.original (scope before).base)

private abbrev localMap := lexicalMap (scope before) face

/-- The reopened function keeps its original slot and its original
    dependent product formation. Its actual name is precomposition. -/
def restrictedFunction : ProjectionRead (scope := restrictScope (scope before) face) (X := old.total) (host := host)
    (localMap before face) (loopCode before) (.variable (projectionSlot before)) where
  function := weakenTerm (localMap before face) (projection before).function
  over point := (projection before).over ((localMap before face).apply point)
  checked := (scope_variable (scope before) face host (projectionSlot before)).trans
    (by rw [projectionAt before]; rfl)
  named := rfl

/-- One clause is a native positive application and the other is its
    written J argument. The term roots are different. -/
def applied (side : Bool) : RawTerm := .positiveApply (.variable (projectionSlot before)) (composite side)

theorem different_roots (side : Bool) : applied before side ≠ composite side := by
  intro same
  contradiction

/-- Both independently checked spellings and both reopened spellings
    share one full native member. The exact contextual comparison
    reads from the original checked J and its strict positive cut. -/
structure Compared (side : Bool) where
  direct : Checked host (scope before) (composite side) before.loopCode
  application : Checked host (scope before) (applied before side) before.loopCode
  recheckedDirect : Checked host (restrictScope (scope before) face) (composite side)
    ((localMap before face).thenMap before.loopCode)
  recheckedApplication : Checked host (restrictScope (scope before) face) (applied before side)
    ((localMap before face).thenMap before.loopCode)
  originalNames : observeMember application.member = observeMember direct.member
  cornerNames : observeMember recheckedApplication.member = observeMember recheckedDirect.member
  directChart : MemberChart (localMap before face) direct.member recheckedDirect.member
  applicationChart : MemberChart (localMap before face) application.member recheckedDirect.member

/-- Recheck both roots on the written external face and derive their
    exact common lexical replay without a supplied equality of outputs. -/
def compare (converts : Reflexive host) (side : Bool) : Compared before face side :=
  let input := retained before
  let changed := SignatureNativeTorusCornerReplay.restrictPrefix input face
  let shared := SignatureNativeTorusCornerReplay.replay (next := restrictScope (scope before) face)
    input (localMap before face) changed converts side
  let fromApplication := reduce (scope := scope before) (X := old.total) (baseMap (old := old)) (loopCode before) (originalFunction before) (converts _) shared.original
  let afterApplication := reduce (scope := restrictScope (scope before) face) (X := old.total) (localMap before face) (loopCode before) (restrictedFunction before face) (converts _) shared.shifted
  ⟨shared.original, fromApplication.val, shared.shifted, afterApplication.val, fromApplication.property,
    afterApplication.property, shared.chart,
    ⟨rfl, shared.chart.observed.trans (congrArg (localMap before face).thenMap fromApplication.property.symm)⟩⟩


section Compile

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause)
open SignatureNativePrefixResolutionDescent (Guard Cover)
open SignatureNativeTwoSpellingCech (Witness Spelling)

variable (converts : Reflexive host) (side : Bool)

/-- Both actual source roots provide the common checked term used
    by the original-face Čech compiler. -/
def normalize (face : Guard (scope before).base) :
    Witness host (scope before) before.loopCode (composite side) (applied before side) face :=
  let checked := compare before face converts side
  ⟨checked.direct, checked.application, checked.recheckedDirect, checked.directChart, checked.applicationChart⟩

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {site : Site P.paths (scope before)} {declared : RawTerm} {target : Target entry host site declared}
  {I : Type v} (clauses : I → Clause target motion)
  (spelling : ∀ i, Spelling (first := composite side) (next := applied before side) (clauses i).written)
  (full : Guard (scope before).base) (cover : Cover full (fun i => (clauses i).face))

/-- Compile a checked union containing the direct J, the positive-root
    application, or both, without a supplied common-member chart. -/
def compile := SignatureNativeTwoSpellingCech.compile (normalize before converts side) clauses spelling full cover

end Compile

section Signed

open SignatureNativePrefixSignedClockSystems (ClockCube face)
open SignatureNativePrefixSignedCornerCharts (meet)
open SignatureNativeCheckedTorus (equalityHost prefixRead)

private abbrev initial := Scope.empty (ClockCube.{0} 2)

/-- Use the checked torus context at two independent signed clocks. -/
def closedCorner : Compared (prefixRead initial equalityHost)
    (meet (SignatureNativePrefixSignedClockSystems.face (0 : Fin 2) false)
      (SignatureNativePrefixSignedClockSystems.face (1 : Fin 2) true)) false :=
  compare (prefixRead initial equalityHost) _ (fun _ => rfl) false

end Signed

end
end NatCubical.Glue.Sections.SignatureNativeTorusProjectionCorner
