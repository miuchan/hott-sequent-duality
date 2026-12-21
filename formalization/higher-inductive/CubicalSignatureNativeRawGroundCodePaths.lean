import CubicalSignatureNativeInstalledCodePathSpines

namespace NatCubical.Glue.Sections.SignatureNativeRawGroundCodePaths

open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeIdentitySource (Header)
open SignatureNativePrefixComputedCodeIdentitySource (realized)
open SignatureKaposiKovacsLargeGuardedFields (Graph MatchingLine codeIdentityLine codeIdentityLine_graph)
open SignatureKaposiKovacsTerminalFields (genericCodeLine generic_codeIdentity_reads)
open SignatureBoundUniverseReplay (namedCodeProof namedCodeProof_reads)
open SignatureNativeCheckedMixedTelescope (lineHeader)
open SignatureNativePrefixCodeLineEndpointPaths (ready)
open SignatureNativePrefixRestrictions (Restriction identity_motion)
open SignatureNativePrefixCodeLineKanRealignment (repairs)
open SignatureNativeMixedRecipeCompiler (Identity NamedIdentity Positive)
open SignatureNativeInstalledCodePathSpines
  (Terminal Program Entry Packet LexicalPath initial specializeProgram specialized reachedRestriction readProgram_replays)
open SignatureNativeRawTapeCompiler (Head RepresentedLine)
open SignatureNativeFreshPositiveUniverseTape (Route)
open SignatureNativeRegularRestriction (PreservesRegular)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

private theorem pullback_unpack_unique {T A D E : Presheaf.{u}} {a : Map A E} {b : Map D E}
    {left : Map T A} {right : Map T D} (old new : TotalPullback a b left right) : old = new := by
  have unpack : old.unpack = new.unpack := old.hom_ext
    (old.unpack_left.trans new.unpack_left.symm) (old.unpack_right.trans new.unpack_right.symm)
  cases old
  cases new
  cases unpack
  rfl

private theorem support_unique {S : Shape P.paths} (old new : P.Supported S) : Eq (α := P.Supported S) old new := by
  funext X Y Z a b fib
  exact pullback_unpack_unique (old a b fib) (new a b fib)

private def identityInto {Q : Prefix B} (input : Shape Q.paths) :
    Morphism input ((Restriction.identity Q).shape input) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves f := identity_motion (S := input) f

private def thenIdentity {Q : Prefix B} (restriction : Restriction P Q) (input : Shape P.paths) :
    Morphism (restriction.shape input) ((restriction.thenDo (.identity Q)).shape input) :=
  (identityInto (restriction.shape input)).thenMap (Restriction.composeShape restriction (.identity Q) input)

private def routeAlong {Q : Prefix B} {next : Scope.{u}} (start actual : Site Q.paths next)
    (arity : Morphism actual.input start.input) : Route start actual where
  restriction := .identity Q
  coordinates := Restriction.Coordinates.identity Q
  arity := arity.thenMap (identityInto start.input)
  keeps := SignatureNativeFreshExternalCertificateAncestry.identity

private def groundProgram {first last : RawTerm} {header : Header host scope first last}
    (terminal : Terminal site header) : Program host site (.codeIdentity first last) :=
  let recipe := SignatureKaposiKovacsDisplayedProductRecursion.Recipe.identity header.lowerRead header.upperRead
  ⟨header.type, recipe, scope, site, first, last, header, .done recipe site, terminal⟩

/-- Retain the whole family installed by an evaluated ground line. -/
def evaluatedEntry {first last : RawTerm} (line : RepresentedLine host site first last) :
    Entry host (Head.codeLine line).bound := by
  rcases line with ⟨lower, upper, ⟨units, paths, supported, matching, kan⟩⟩
  have same : Eq (α := P.Supported site.input) supported (P.generated_supported site.generated) :=
    support_unique supported (P.generated_supported site.generated)
  change Eq (α := P.Supported site.input) @supported _ at same
  subst supported
  let header := lineHeader lower.evaluate upper.evaluate
  let terminal : Identity site header := ⟨lower.evaluate.action, upper.evaluate.action, units, paths, matching, kan⟩
  let program := groundProgram (.evaluated terminal)
  let actual : Head host site (.codeIdentity first last) :=
    .codeLine ⟨lower, upper, terminal.operations⟩
  let restriction := actual.installation.restriction
  let earlier : Morphism actual.bound.input (restriction.shape site.input) :=
    ⟨fun _ => Map.identityMap _, fun _ => rfl, fun f => identity_motion (S := site.input) f.native.old⟩
  let arity := earlier.thenMap (thenIdentity restriction site.input)
  exact ⟨P, scope, site, _, program, routeAlong program.head.bound actual.bound arity,
    PreservesRegular.identity _, Map.identityMap _⟩

/-- Retain the actual chosen signed names of a directly installed named line. -/
def namedEntry {first last : RawTerm} (line : SignatureNativeRawNamedCodeIdentity.Checked host site first last) :
    Entry host (Head.namedCodeLine line).bound :=
  let terminal : NamedIdentity site line.header :=
    ⟨line.lower.tree.evaluate.action, line.upper.tree.evaluate.action, line.terminal, rfl, line.motion, line.named,
      line.matching, repairs P _ _ line.matching⟩
  let program := groundProgram (.named terminal)
  let actual := Head.namedCodeLine line
  let arity := thenIdentity line.restriction site.input
  ⟨P, scope, site, _, program, routeAlong program.head.bound actual.bound arity, PreservesRegular.identity _, Map.identityMap _⟩

open SignatureNativeInstalledUniverseSpines (Cursor Operands)

private def advanceWith {written : RawType} (functions : SignatureNativeInstalledCodePathSpines.Functions host site)
    (selected : Head host site written) (fresh : Entry host selected.bound) :
    SignatureNativeInstalledCodePathSpines.Functions host selected.bound :=
  { functions.advance selected with atAddress := fun
    | 0 => some fresh
    | slot + 1 => (functions.atAddress slot).map (fun entry => entry.advance selected) }

/-- Keep direct identity proofs in the same slots as installed mixed functions. -/
def advanceShared {written : RawType} (functions : SignatureNativeInstalledCodePathSpines.Functions host site)
    (selected : Head host site written) : SignatureNativeInstalledCodePathSpines.Functions host selected.bound :=
  match selected with
  | .codeLine line => advanceWith functions (.codeLine line) (evaluatedEntry line)
  | .namedCodeLine line => advanceWith functions (.namedCodeLine line) (namedEntry line)
  | other => functions.advance other

theorem advanceShared_older {written : RawType} (functions : SignatureNativeInstalledCodePathSpines.Functions host site)
    (selected : Head host site written) (slot : Nat) : (advanceShared functions selected).atAddress (slot + 1) =
      (functions.atAddress slot).map (fun entry => entry.advance selected) := by
  cases selected <;> rfl

theorem advanceShared_evaluated {first last : RawTerm} (functions : SignatureNativeInstalledCodePathSpines.Functions host site)
    (line : RepresentedLine host site first last) :
    (advanceShared functions (.codeLine line)).atAddress 0 = some (evaluatedEntry line) := rfl

theorem advanceShared_named {first last : RawTerm} (functions : SignatureNativeInstalledCodePathSpines.Functions host site)
    (line : SignatureNativeRawNamedCodeIdentity.Checked host site first last) :
    (advanceShared functions (.namedCodeLine line)).atAddress 0 = some (namedEntry line) := rfl

theorem advanceShared_resolved {first last : RawTerm}
    (functions : SignatureNativeInstalledCodePathSpines.Functions host site)
    (lower : SignatureNativeLocalizedDecodedPoint.Checked host site first)
    (upper : SignatureNativeLocalizedDecodedPoint.Checked host site last) :
    (advanceShared functions (.resolvedCodeLine lower upper)).resolvedAt 0 =
      some (SignatureNativeInstalledCodePathSpines.ResolvedEntry.install lower upper) := rfl

theorem advanceShared_resolved_older {written : RawType}
    (functions : SignatureNativeInstalledCodePathSpines.Functions host site)
    (selected : Head host site written) (slot : Nat) :
    (advanceShared functions selected).resolvedAt (slot + 1) =
      (functions.resolvedAt slot).map (fun entry => entry.advance selected) := by
  cases selected <;> rfl

/-- A whole code path is read either at a variable or through the written mixed application. -/
def readShared (functions : SignatureNativeInstalledCodePathSpines.Functions host site)
    (operands : Operands host site) (source : RawTerm) : Option (Packet host site source) :=
  match source with
  | .variable slot => (functions.atAddress slot).bind fun entry => entry.read operands slot []
  | other => functions.readWith operands other

private def freshLexical {first last : RawTerm} (header : Header host scope first last) :
    LexicalPath host (scope.bind header.type) (.variable 0) :=
  let line := genericCodeLine scope header.lower header.upper
  ⟨line.codeIdentity, namedCodeProof line, generic_codeIdentity_reads scope header.lower header.upper⟩

private theorem line_ext {A : Context.{u}} {first last : NamedLine A russellUniverse.{u}}
    (values : @first.value = @last.value) (ends : first.endpoint = last.endpoint) : first = last := by
  cases first
  cases last
  cases values
  cases ends
  rfl

private theorem lexicalChart {A : Context.{u}} {chart : Map A scope.total} {first last : RawTerm}
    (header : Header host scope first last) (graph : Graph header.type chart) :
    (freshLexical header).line.substitute graph.lift = (codeIdentityLine header.lower header.upper graph).line := by
  let line := genericCodeLine scope header.lower header.upper
  change (SignatureLexical.largeLine line.codeIdentity (namedCodeProof line)).substitute graph.lift = _
  rw [namedCodeProof_reads]
  apply line_ext
  · funext d probe
    exact congrArg (fun value : header.identity.family.total.At d => value.2.value.2)
      (congrArg (fun map => map.apply probe) graph.lift_value)
  · funext side
    cases side
    · exact congrArg (fun map => map.thenMap header.lower.name) graph.lift_over
    · exact congrArg (fun map => map.thenMap header.upper.name) graph.lift_over

section ResolvedLine

open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation renaming
  header → resolvedHeader, bound → resolvedBound, ends → resolvedEnds,
  earlierSite → resolvedEarlierSite, realized → resolvedWhole

variable {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)

/-- Read the original fresh proof at slot zero. Its old arguments still
    use the original lexical site, with the whole line selected from
    the installed common resolution. -/
def resolvedFresh : LexicalPath host (scope.bind (resolvedHeader lower upper).type) (.variable 0) :=
  freshLexical (resolvedHeader lower upper)

theorem resolvedFresh_replays :
    SignatureNativeInstalledCodePathSpines.lexicalPath host (scope.bind (resolvedHeader lower upper).type) (.variable 0) =
      some (resolvedFresh lower upper) :=
  SignatureNativeInstalledCodePathSpines.lexicalPath_replays (resolvedFresh lower upper)

/-- Reading the fresh lexical proof recovers every cube of the actual
    whole stored line, including both original signed names. -/
theorem resolvedFresh_line (X : SignatureNativePrefixCodeLineModels.Model (resolvedEnds lower upper)) :
    (resolvedFresh lower upper).line.substitute ((resolvedBound lower upper).chart X) = (resolvedWhole lower upper X).line :=
  let header := resolvedHeader lower upper
  let selected := SignatureNativePrefixCodeIdentitySource.matching (resolvedEarlierSite lower upper) header
    (resolvedWhole lower upper) X
  (lexicalChart header selected.graph).trans (congrArg MatchingLine.line
    (codeIdentityLine_graph header.lower header.upper selected))

end ResolvedLine

private theorem readsZero {Q : Prefix B} {next : Scope.{u}} {finish : Site Q.paths next}
    (entry : Entry host finish) (operands : Operands host finish) (lexical : LexicalPath host next (.variable 0))
    {reached : Cursor (reachedRestriction entry.program entry.route) entry.program.terminalSite finish}
    (consumed : specializeProgram entry.program entry.route entry.base operands [] = some reached)
    (observes : ∀ X, (specialized entry.program entry.route reached X).line = lexical.line.substitute (finish.chart X)) :
    (entry.read operands 0 []).isSome := by
  let read : SignatureNativeInstalledCodePathSpines.Read entry.program entry.route (.variable 0) :=
    ⟨reached, lexical, observes⟩
  refine Option.isSome_iff_exists.mpr ⟨⟨entry, read⟩, ?_⟩
  unfold Entry.read
  rw [readProgram_replays entry.program entry.route entry.base operands 0 [] read consumed] <;> rfl

/-- A newly installed named line is read from the actual fresh variable. -/
theorem named_fresh {first last : RawTerm} (functions : SignatureNativeInstalledCodePathSpines.Functions host site)
    (line : SignatureNativeRawNamedCodeIdentity.Checked host site first last) (operands : Operands host line.bound) :
    (readShared (advanceShared functions (.namedCodeLine line)) operands (.variable 0)).isSome := by
  change (((advanceShared functions (.namedCodeLine line)).atAddress 0).bind
    (fun entry => entry.read operands 0 [])).isSome
  rw [advanceShared_named]
  let entry := namedEntry line
  refine readsZero entry operands (freshLexical line.header)
    (reached := initial entry.program entry.route entry.base) rfl ?_
  intro X
  let whole := realized site line.header line.lower.tree.evaluate.action line.upper.tree.evaluate.action X
  change (whole.reindex (Map.identityMap _)).line = _
  rw [whole.reindex_line]
  let terminal := SignatureNativePrefixCodeIdentitySource.matching line.earlierSite line.header
    (realized site line.header line.lower.tree.evaluate.action line.upper.tree.evaluate.action) X
  exact ((lexicalChart line.header terminal.graph).trans
    (congrArg MatchingLine.line (codeIdentityLine_graph line.header.lower line.header.upper terminal))).symm

/-- A newly installed evaluated line is read from the actual fresh variable. -/
theorem evaluated_fresh {first last : RawTerm} (functions : SignatureNativeInstalledCodePathSpines.Functions host site)
    (line : RepresentedLine host site first last) (operands : Operands host (Head.codeLine line).bound) :
    (readShared (advanceShared functions (.codeLine line)) operands (.variable 0)).isSome := by
  rcases line with ⟨lower, upper, ⟨units, paths, supported, matching, kan⟩⟩
  have same : Eq (α := P.Supported site.input) supported (P.generated_supported site.generated) :=
    support_unique supported (P.generated_supported site.generated)
  change Eq (α := P.Supported site.input) @supported _ at same
  subst supported
  let line : RepresentedLine host site first last := ⟨lower, upper,
    ⟨units, paths, P.generated_supported site.generated, matching, kan⟩⟩
  change (((advanceShared functions (.codeLine line)).atAddress 0).bind
    (fun entry => entry.read operands 0 [])).isSome
  rw [advanceShared_evaluated]
  let entry := evaluatedEntry line
  let header := lineHeader lower.evaluate upper.evaluate
  refine readsZero entry operands (freshLexical header)
    (reached := initial entry.program entry.route entry.base) rfl ?_
  intro X
  let whole := realized site header lower.evaluate.action upper.evaluate.action X
  change (whole.reindex (Map.identityMap _)).line = _
  rw [whole.reindex_line]
  let selected := SignatureNativePrefixComputedCodeIdentitySource.oldSite site header lower.evaluate.action
    upper.evaluate.action (fun f => ready f paths)
  let terminal := SignatureNativePrefixCodeIdentitySource.matching selected header
    (realized site header lower.evaluate.action upper.evaluate.action) X
  exact ((lexicalChart header terminal.graph).trans
    (congrArg MatchingLine.line (codeIdentityLine_graph header.lower header.upper terminal))).symm

end
end NatCubical.Glue.Sections.SignatureNativeRawGroundCodePaths
