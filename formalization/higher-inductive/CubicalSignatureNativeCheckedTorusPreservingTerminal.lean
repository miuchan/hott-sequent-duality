import CubicalSignatureNativeSmallAttachmentTerminal
import CubicalSignatureNativeCheckedTorusPreservingCategory
import CubicalSignatureNativeCheckedTorusFifthFull
import CubicalSignatureNativeCheckedTorusSelectedName
import CubicalSignatureNativeCheckedTorusSelectedPullbackReflection

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingTerminal

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusFifthFull (recordedLift)
open SignatureNativeCheckedTorusPreservingCategory (preserving)
open SignatureNativeCheckedTorusRecordedPreserves (Preserves)
open SignatureNativeCheckedTorusSelectedName (ChecksJ selected selected_reads)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

universe u

noncomputable section

private theorem target_kan {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
    {attached : Attachment arity} {A B B' : Model attached} (same : B = B') (f : Arrow A B)
    (keeps : f.display.value.Preserves A.family.kan B.family.kan) :
    (MarkedComma.castArrow (A := category attached) rfl same f : Arrow A B').display.value.Preserves
      A.family.kan B'.family.kan := by
  cases same
  exact keeps

private theorem unique_to_unit {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
    (attached : Attachment arity) {A B : Model attached}
    (same : SignatureNativeSmallAttachmentTerminal.model attached = B) (f g : Arrow A B) : f = g := by
  cases same
  exact (SignatureNativeSmallAttachmentTerminal.unique attached A f).trans
    (SignatureNativeSmallAttachmentTerminal.unique attached A g).symm

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local irreducible] SignatureNativeCheckedTorusPrefix.installed
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)
private abbrev attached := attachment site.input Globular.{u}

abbrev geometric := SignatureNativeSmallAttachmentTerminal.model (attached site)

variable (checks : ChecksJ site host converts (geometric site))
  (source : RecordedModel (D site host converts))

/-- Read the actual fifth member of the unit attachment. -/
abbrev model := selected site host converts (geometric site) checks

private abbrev exactTarget := (selected_reads site host converts (geometric site) checks).symm

private abbrev raw := SignatureNativeSmallAttachmentTerminal.arrow (attached site) ((view site host converts).obj source)

private abbrev named := MarkedComma.castArrow (A := category (attached site)) rfl
  (exactTarget site host converts checks) (raw site host converts source)

/-- Lift the unique terminal attachment arrow to the checked name. -/
abbrev arrow := (recordedLift site host converts).lift (named site host converts checks source)

private abbrev arrow_reads := (recordedLift site host converts).reads (named site host converts checks source)

theorem preserves : Preserves site host converts (arrow site host converts checks source) :=
  (congrArg (fun f : Arrow ((view site host converts).obj source)
    ((view site host converts).obj (model site host converts checks)) =>
    f.display.value.Preserves ((view site host converts).obj source).family.kan
      ((view site host converts).obj (model site host converts checks)).family.kan)
    (arrow_reads site host converts checks source)).mpr
    (target_kan (exactTarget site host converts checks) (raw site host converts source)
      (SignatureNativeSmallAttachmentTerminal.preserves (attached site) ((view site host converts).obj source)))

abbrev unique (candidate : RecordedArrow (D site host converts) source (model site host converts checks)) :=
  ((recordedLift site host converts).recovers candidate).symm.trans
    (congrArg (recordedLift site host converts).lift
      (unique_to_unit (attached site) (exactTarget site host converts checks)
        ((view site host converts).map candidate) (named site host converts checks source)))

/-- The terminal arrow belongs to the chosen-Kan-preserving category. -/
abbrev preservingArrow : (preserving site host converts).Hom source (model site host converts checks) :=
  ⟨arrow site host converts checks source, @preserves K P scope site host (@converts) checks source⟩

abbrev preserving_unique
    (candidate : (preserving site host converts).Hom source (model site host converts checks)) :
    candidate = preservingArrow site host converts checks source :=
  Subtype.ext (unique site host converts checks source candidate.val)

private abbrev actualChecks :=
  @SignatureNativeCheckedTorusSelectedPullbackReflection.checks_of_injective_projection K P scope site host (@converts)
    (geometric site) (SignatureNativeSmallAttachmentTerminal.project_injective (attached site))

/-- The actual checker-selected unit display, terminal among the
    chosen-Kan-preserving fifth models. -/
abbrev terminal := model site host converts (actualChecks site host converts)

/-- The forgetful comparison identifies the actual selected terminal
    with the unit geometric attachment. -/
abbrev terminal_reads := selected_reads site host converts (geometric site) (actualChecks site host converts)

abbrev recordedToTerminal := arrow site host converts (actualChecks site host converts) source

abbrev recordedToTerminal_unique (candidate : RecordedArrow (D site host converts) source (terminal site host converts)) :
    candidate = recordedToTerminal site host converts source :=
  unique site host converts (actualChecks site host converts) source candidate

abbrev toTerminal := preservingArrow site host converts (actualChecks site host converts) source

abbrev toTerminal_unique (candidate : (preserving site host converts).Hom source (terminal site host converts)) :
    candidate = toTerminal site host converts source :=
  preserving_unique site host converts (actualChecks site host converts) source candidate

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingTerminal
