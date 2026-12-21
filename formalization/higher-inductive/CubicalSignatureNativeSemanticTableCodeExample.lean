import CubicalSignatureNativeSemanticCodeLineSearch
import CubicalSignatureNativeIndexedExternalApplicationExample

namespace NatCubical.Glue.Sections.SignatureNativeSemanticTableCodeExample

open SignatureKaposiKovacsSyntax (RawTerm RawType)
open SignatureNativeExternalKernelExample (host)
open SignatureNativeIndexedExternalApplicationExample (operand reached)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixTables (tabulate tabulateParameter readSlot readSlot_coordinate)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawAutomaticDomains (indexCandidates)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureNativeUnannotatedSignedRecursiveExample (originalModel)
open RelativeMapHomotopy (endPosition)
open BoundSides (CubeSub)

noncomputable section

private abbrev base := SignatureNativePathInputRule.Clock.{0}
private abbrev old := Prefix.native base
private abbrev earlier := SignatureNativeIndexedExternalApplicationExample.site
private abbrev sourceRead := SignatureNativeIndexedExternalApplicationExample.candidate

private abbrev tableInput := tabulate (Map.identityMap reached.base) earlier.parameter
private abbrev parameter := tabulateParameter (Map.identityMap reached.base) earlier.parameter

/-- Evaluate the actual table at its own named parameter. In particular
    the evaluation preserves the complete native trajectory. -/
def argument : Morphism tableInput earlier.input :=
  readSlot (Map.identityMap reached.base) earlier.parameter (Morphism.id tableInput) parameter (fun _ => rfl)

theorem argument_parameter (X : old.models.Obj) :
    (argument.map X).thenMap (earlier.parameter.map X) = parameter.map X :=
  readSlot_coordinate (Map.identityMap reached.base) earlier.parameter (Morphism.id tableInput) parameter
    (fun _ => rfl) X

/-- Rechart the same checked external binder over a genuine dependent
    table. The stored arity constructor is a table, with no enumerated
    native index candidates. -/
def site : Site old.paths reached where
  input := tableInput
  generated := .table (Map.identityMap reached.base) earlier.parameter earlier.generated
  parameter := parameter
  chart X := (argument.map X).thenMap (earlier.chart X)
  over X := (congrArg (argument.map X).thenMap (earlier.over X)).trans (argument_parameter X)

/-- The application still denotes the actual carrier at the index
    obtained by first evaluating this table at its named slot. -/
def candidate : CodeRead host site operand where
  code := sourceRead.code
  checked := sourceRead.checked
  index := argument.thenMap sourceRead.index
  agrees X := congrArg (argument.map X).thenMap (sourceRead.agrees X)

theorem candidates_empty : indexCandidates site.generated = [] := rfl

/-- Turn any original argument into a table by naming each generalized
    slot with the corresponding restriction of that argument. -/
def tableOf (X : old.models.Obj) {d : Nat} (point : (earlier.input.space X).At d) :
    (tableInput.space X).At d :=
  ⟨(earlier.parameter.map X).apply point, {
    apply sub _ _ := (earlier.input.space X).restrict point sub
    atArgument sub _ fits := ((earlier.parameter.map X).natural point sub).symm.trans fits.symm
    natural sub _ _ next _ := (earlier.input.space X).compose point sub next
    congruent same _ _ _ := (earlier.input.space X).congruent point same }⟩

/-- At its own named parameter the identity-indexed table reads exactly
    the original argument, in every cube degree. -/
theorem tableOf_reads (X : old.models.Obj) {d : Nat} (point : (earlier.input.space X).At d) :
    (argument.map X).apply (tableOf X point) = point :=
  (earlier.input.space X).identity point

private def oldVertex : (earlier.input.space originalModel).At 0 := fun side =>
  match side with
  | false => ⟨⟨endPosition false⟩, PUnit.unit⟩
  | true => ⟨endPosition true⟩

/-- The witness uses an inhabited native table over the original
    two-coordinate carrier site. -/
def vertex : (site.input.space originalModel).At 0 :=
  tableOf originalModel oldVertex

theorem vertex_reads : (argument.map originalModel).apply vertex = oldVertex :=
  tableOf_reads originalModel oldVertex

/-- The checked code is present, but the finite inherited list cannot
    select its particular whole native index. -/
theorem finite_misses :
    SignatureNativeComputedEndpointIdentityReads.infer host site operand = none := by
  cases chosen : SignatureNativeComputedEndpointIdentityReads.infer host site operand with
  | none => rfl
  | some read =>
    have present := SignatureNativeComputedEndpointIdentityReads.infer_present host site chosen
    rw [candidates_empty] at present
    cases present

theorem semantic_finds : (SignatureNativeSemanticCodeLineSearch.infer host site operand).isSome :=
  (SignatureNativeSemanticCodeLineSearch.infer_iff operand).mpr ⟨candidate⟩

abbrev identity := RawType.codeIdentity operand operand
abbrev readLine := SignatureNativeSemanticCodeLineSearch.readLine host site operand operand

theorem semantic_line : readLine.isSome :=
  SignatureNativeSemanticCodeLineSearch.line_complete candidate candidate

/-- The semantic reader uses its exact selected index for both endpoints.
    It preserves the original classifier on the evaluated table, not just
    the existence of an endpoint or the lexical code token. -/
theorem line_reads {found} (accepted : readLine = some found) :
    ∃ read : CodeRead host site operand,
      SignatureNativeSemanticCodeLineSearch.infer host site operand = some read ∧
      (∀ side, found.ends side = SignatureNativePrefixNativePullbackDisplays.endpoint read.index) ∧
      (∀ side X, ((found.ends side).family X).classify =
        (argument.map X).thenMap ((sourceRead.index.map X).thenMap (SignatureNativeDependentSortDisplays.classify X))) ∧
      RawType.elaborate host reached identity = some found.header.type := by
  obtain ⟨read, selected⟩ := Option.isSome_iff_exists.mp semantic_finds
  have named : readLine = some (SignatureNativeComputedEndpointIdentityReads.line
      (SignatureNativeComputedEndpointIdentityReads.certify read)
      (SignatureNativeComputedEndpointIdentityReads.certify read)) := by
    simp only [readLine, SignatureNativeSemanticCodeLineSearch.readLine, SignatureNativeSemanticCodeLineSearch.readOperand,
      selected, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  have same := Option.some.inj (accepted.symm.trans named)
  subst found
  have exactSide (side : Bool) :
      (SignatureNativeComputedEndpointIdentityReads.line
        (SignatureNativeComputedEndpointIdentityReads.certify read)
        (SignatureNativeComputedEndpointIdentityReads.certify read)).ends side =
        SignatureNativePrefixNativePullbackDisplays.endpoint read.index := by
    cases side <;> exact SignatureNativeComputedEndpointIdentityReads.certify_endpoint read
  refine ⟨read, selected, exactSide, ?_, (SignatureNativeComputedEndpointIdentityReads.line _ _).accepts⟩
  intro side X
  rw [exactSide side]
  have equal := Option.some.inj (read.checked.symm.trans candidate.checked)
  exact (classify_reindex _ _).trans ((read.agrees X).symm.trans
    ((congrArg (fun code => (site.chart X).thenMap code.name) equal).trans (candidate.agrees X)))

end
end NatCubical.Glue.Sections.SignatureNativeSemanticTableCodeExample
