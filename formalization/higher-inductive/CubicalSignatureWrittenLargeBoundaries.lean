import CubicalSignatureMixedGuardCompiler
import CubicalEquivalenceOperationHomotopy

namespace NatCubical.Glue.Sections.SignatureWrittenLargeBoundaries

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open RelativeMapHomotopy (intervalBase intervalDrop intervalEnd)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsLargeGuardedFields (Graph Boundary Satisfies choose choose_replays universeGraph
  MatchingLine codeIdentityLine)
open SignatureKaposiKovacsTerminalSpines (Cursor)
open SignatureBoundUniverseReplay (namedCodeProof)

universe u m v w

noncomputable section

section Signed

variable {X Y A : Context.{u}}

/-- Evaluate the actual named line at an arbitrary interval coordinate,
including generalized cubical names. -/
def cylinder (line : NamedLine X russellUniverse.{u}) : Map (intervalBase X) russellUniverse.{u} where
  apply point := Quot.lift
    (fun time => russellUniverse.restrict (line.value point.1) (substituteNewest (time 0)))
    (fun _ _ same => russellUniverse.congruent _ (substituteNewest_equiv (same 0))) point.2
  natural point sub := by
    obtain ⟨parameter, time⟩ := point
    induction time using Quot.ind with
    | mk time =>
      change russellUniverse.restrict
          (russellUniverse.restrict (line.value parameter) (substituteNewest (time 0))) sub =
        russellUniverse.restrict (line.value (X.restrict parameter sub)) (substituteNewest ((time 0).subst sub))
      rw [russellUniverse.compose, substituteNewest_restrict, ← russellUniverse.compose, line.natural]

theorem cylinder_end (line : NamedLine X russellUniverse.{u}) (side : Bool) :
    (intervalEnd X side).thenMap (cylinder line) = line.endpoint side := by
  apply Map.equal_of_apply_eq
  intro d point
  cases side
  · exact line.end_at point false
  · exact line.end_at point true

def intervalMap (change : Map Y X) : Map (intervalBase Y) (intervalBase X) where
  apply point := (change.apply point.1, point.2)
  natural point sub := Prod.ext (change.natural point.1 sub) rfl

theorem intervalEnd_change (change : Map Y X) (side : Bool) :
    (intervalEnd Y side).thenMap (intervalMap change) = change.thenMap (intervalEnd X side) :=
  Map.equal_of_apply_eq fun _ => rfl

theorem cylinder_substitute (line : NamedLine X russellUniverse.{u}) (change : Map Y X) :
    cylinder (line.substitute change) = (intervalMap change).thenMap (cylinder line) :=
  Map.equal_of_apply_eq fun _ => rfl

/-- The ordinary generic universe formation over the parameter context
contains the interpreted code cylinder. -/
def cylinderGraph (line : NamedLine X russellUniverse.{u}) :
    Graph (TypeForm.universeType (Γ := X)) (intervalDrop X) :=
  universeGraph (intervalDrop X) (cylinder line)

/-- Signed tests are the two literal face inclusions and the code
maps supplied by the original endpoint readings. -/
def tests (expected : Bool → Map X russellUniverse.{u}) (side : Bool) :
    Boundary (TypeForm.universeType (Γ := X)) (intervalDrop X) where
  context := X
  along := intervalEnd X side
  expected := universeGraph ((intervalEnd X side).thenMap (intervalDrop X)) (expected side)

theorem signed_test_iff (line : NamedLine X russellUniverse.{u}) (expected : Bool → Map X russellUniverse.{u}) (side : Bool) :
    (tests expected side).along.thenMap (cylinderGraph line).value = (tests expected side).expected.value ↔
      line.endpoint side = expected side := by
  constructor
  · intro equal
    let codeProjection : Map ((TypeForm.universeType (Γ := X)).formed.total) russellUniverse.{u} :=
      ⟨fun point => point.2, fun _ _ => rfl⟩
    have names := congrArg (fun map => map.thenMap codeProjection) equal
    exact (cylinder_end line side).symm.trans names
  · intro equal
    apply Map.equal_of_apply_eq
    intro d point
    exact Sigma.ext rfl (heq_of_eq
      (congrArg (fun map => map.apply point) ((cylinder_end line side).trans equal)))

theorem satisfies_iff (line : NamedLine X russellUniverse.{u}) (expected : Bool → Map X russellUniverse.{u}) :
    Satisfies (cylinderGraph line) (tests expected) ↔
      line.endpoint false = expected false ∧ line.endpoint true = expected true := by
  constructor
  · intro checks
    exact ⟨(signed_test_iff line expected false).mp (checks false),
      (signed_test_iff line expected true).mp (checks true)⟩
  · rintro ⟨lower, upper⟩ side
    apply (signed_test_iff line expected side).mpr
    cases side
    · exact lower
    · exact upper

def chooseSigned (line : NamedLine X russellUniverse.{u}) (expected : Bool → Map X russellUniverse.{u}) :=
  choose (cylinderGraph line) (tests expected)

/-- The adapted guard selector checks literal endpoint maps. It only
retains a candidate whose two original signed equations hold. -/
theorem chooseSigned_iff (line : NamedLine X russellUniverse.{u}) (expected : Bool → Map X russellUniverse.{u}) :
    (chooseSigned line expected).isSome ↔
      line.endpoint false = expected false ∧ line.endpoint true = expected true :=
  (SignatureKaposiKovacsLargeGuardedFields.choose_iff _ _).trans (satisfies_iff line expected)

theorem chooseSigned_replays (line : NamedLine X russellUniverse.{u}) (expected : Bool → Map X russellUniverse.{u})
    (checked : Satisfies (cylinderGraph line) (tests expected)) :
    chooseSigned line expected = some ⟨cylinderGraph line, rfl, checked⟩ :=
  choose_replays _ _ checked

def writtenEndpoints (first next : Term A russellUniverse.{u}) (change : Map X A) (side : Bool) : Map X russellUniverse.{u} :=
  change.thenMap (if side then next.name else first.name)

theorem matching_satisfies (first next : Term A russellUniverse.{u}) (change : Map X A)
    (matched : MatchingLine first next change) :
    Satisfies (cylinderGraph matched.line) (tests (writtenEndpoints first next change)) :=
  (satisfies_iff _ _).mpr ⟨matched.lower, matched.upper⟩

theorem graph_signed_replays (first next : Term A russellUniverse.{u}) (change : Map X A)
    (graph : Graph (.codeIdentity first next) change) :
    let matched := codeIdentityLine first next graph
    chooseSigned matched.line (writtenEndpoints first next change) =
      some ⟨cylinderGraph matched.line, rfl, matching_satisfies first next change matched⟩ :=
  chooseSigned_replays _ _ (matching_satisfies first next change (codeIdentityLine first next graph))

/-- Strict signed tests reindex along any contextual substitution.
The chosen code line is weakened as one whole natural line. -/
theorem signed_substitute (line : NamedLine X russellUniverse.{u}) (expected : Bool → Map X russellUniverse.{u})
    (checked : (chooseSigned line expected).isSome) (change : Map Y X) :
    (chooseSigned (line.substitute change) (fun side => change.thenMap (expected side))).isSome := by
  obtain ⟨lower, upper⟩ := (chooseSigned_iff line expected).mp checked
  exact (chooseSigned_iff _ _).mpr ⟨congrArg change.thenMap lower, congrArg change.thenMap upper⟩

end Signed

section Cursor

variable {A : Context.{u}} {native : Host.{u}} {current : Scope.{u}} {source : RawTerm}
  (first next : Term A russellUniverse.{u}) (cursor : Cursor native current (.codeIdentity first next) source)

/-- An applied historical declaration uses its selected dependent
parameter and its original checked proof of the whole code line. -/
theorem cursor_signed_exact :
    let line := cursor.sectionValue.codeLine first next
    (chooseSigned line (writtenEndpoints first next cursor.sectionValue.parameter)).isSome ∧
      (RawTerm.elaborate native current source).bind Value.eraseCore =
        some (.codePath line.codeIdentity (namedCodeProof line)) := by
  let line := cursor.sectionValue.codeLine first next
  refine ⟨(chooseSigned_iff _ _).mpr ?_, cursor.codeIdentity_reads first next⟩
  exact ⟨cursor.sectionValue.codeLine_endpoint first next false, cursor.sectionValue.codeLine_endpoint first next true⟩

end Cursor

section Written

open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsExternalAtlas (Choices readChoice terminalAt)
open SignatureKaposiKovacsTerminalFields (Leaf leafAt genericCodeLine generic_codeIdentity_endpoints generic_codeIdentity_reads)

/-- Product binders keep the terminal code identity and its written
endpoint expressions. A universe declaration alone has no signed tests. -/
def IdentityTerminal : RawType → Prop
  | .codeIdentity _ _ => True
  | .positiveProduct _ body | .externalProduct _ body => IdentityTerminal body
  | .typeUniverse | .decode _ => False

structure CheckedIdentity (host : Host.{u}) (scope : Scope.{u}) (written : RawType) (formed : TypeForm scope.total) where
  leftSource : RawTerm
  rightSource : RawTerm
  first : Term scope.total russellUniverse.{u}
  next : Term scope.total russellUniverse.{u}
  written_exact : written = .codeIdentity leftSource rightSource
  formed_exact : formed = .codeIdentity first next
  left : RawTerm.code host scope leftSource = some first
  right : RawTerm.code host scope rightSource = some next

namespace CheckedIdentity

variable {host : Host.{u}} {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}

def ofLeaf : Leaf host scope written formed → Option (CheckedIdentity host scope written formed)
  | .sort | .member _ => none
  | .codeIdentity left right => some ⟨_, _, _, _, rfl, rfl, left, right⟩

theorem ofLeaf_iff (leaf : Leaf host scope written formed) :
    (ofLeaf leaf).isSome ↔ IdentityTerminal written := by
  cases leaf <;> simp [ofLeaf, IdentityTerminal]

variable (checked : CheckedIdentity host scope written formed)

def line : NamedLine (scope.bind formed).total russellUniverse.{u} :=
  cast (congrArg (fun form => NamedLine (scope.bind form).total russellUniverse.{u}) checked.formed_exact.symm)
    (genericCodeLine scope checked.first checked.next)

def expected : Bool → Map (scope.bind formed).total russellUniverse.{u} :=
  writtenEndpoints checked.first checked.next (TypeAt.here formed).atCurrent.projection

def signedTests := tests checked.expected

theorem source_read (side : Bool) :
    RawTerm.code host scope (if side then checked.rightSource else checked.leftSource) =
      some (if side then checked.next else checked.first) := by
  cases side
  · exact checked.left
  · exact checked.right

/-- The actual generic proof at local variable zero is read as the
whole line whose signed fragment is being checked. -/
theorem native_line :
    (RawTerm.elaborate host (scope.bind formed) (.variable 0)).bind Value.eraseCore =
      some (.codePath checked.line.codeIdentity (namedCodeProof checked.line)) := by
  obtain ⟨_, _, first, next, _, rfl, _, _⟩ := checked
  exact generic_codeIdentity_reads (host := host) scope first next

theorem endpoint_exact (side : Bool) : checked.line.endpoint side = checked.expected side := by
  obtain ⟨_, _, first, next, _, rfl, _, _⟩ := checked
  exact generic_codeIdentity_endpoints scope first next side

theorem signed_selected :
    let evidence := (satisfies_iff checked.line checked.expected).mpr
      ⟨checked.endpoint_exact false, checked.endpoint_exact true⟩
    chooseSigned checked.line checked.expected = some ⟨cylinderGraph checked.line, rfl, evidence⟩ :=
  chooseSigned_replays _ _ ((satisfies_iff _ _).mpr ⟨checked.endpoint_exact false, checked.endpoint_exact true⟩)

end CheckedIdentity

variable {host : Host.{u}} {B : Context.{u}} {scope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  (recipe : Recipe host scope written formed) (chart : Map B scope.base)

theorem terminal_identity (choice : Choices.{u,m} recipe chart) :
    IdentityTerminal (terminalAt recipe chart choice).written ↔ IdentityTerminal written := by
  induction recipe with
  | universeType | decoded | identity => rfl
  | positive _ _ ih => exact ih chart choice
  | external _ _ ih => exact ih _ choice.2

structure SelectedIdentity (tokens : List Nat) where
  choice : Choices.{u,m} recipe chart
  read : readChoice recipe chart tokens = some choice
  checked : let result := terminalAt recipe chart choice
    CheckedIdentity host result.scope result.written result.type

/-- Run the actual native branch selector before generating the two
signed guards in the terminal branch's dependent context. -/
def readSigned (tokens : List Nat) : Option (SelectedIdentity.{u,m} recipe chart tokens) :=
  (readChoice.{u,m} recipe chart tokens).attach.bind fun selected =>
    (CheckedIdentity.ofLeaf (leafAt recipe chart selected.val)).map fun checked =>
      ⟨selected.val, selected.property, checked⟩

theorem readSigned_iff (tokens : List Nat) :
    (readSigned.{u,m} recipe chart tokens).isSome ↔ IdentityTerminal written ∧
      (readChoice.{u,m} recipe chart tokens).isSome := by
  constructor
  · intro accepted
    let chosen := (readSigned.{u,m} recipe chart tokens).get accepted
    refine ⟨(terminal_identity recipe chart chosen.choice).mp ?_, Option.isSome_of_eq_some chosen.read⟩
    rw [chosen.checked.written_exact]
    exact True.intro
  · rintro ⟨identity, available⟩
    let choice := (readChoice.{u,m} recipe chart tokens).get available
    have found : readChoice.{u,m} recipe chart tokens = some choice := (Option.some_get available).symm
    have leaf := (CheckedIdentity.ofLeaf_iff (leafAt recipe chart choice)).mpr
      ((terminal_identity recipe chart choice).mpr identity)
    unfold readSigned
    rw [Option.attach_eq_some _ ⟨choice, found⟩, Option.bind_some, Option.isSome_map]
    exact leaf

end Written

section Mixed

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureCompleteSignature (TypeHost)
open SignatureKaposiKovacsLargeGuardedFields (AcceptedLarge BoundaryPolicy LargeTerminal admitLarge admitLarge_iff)
open SignatureMixedGuardCompiler (OrdinaryCase Policy)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsExternalAtlas (readChoice)

variable (host : Host.{u}) (scope : Scope.{u}) (written : RawType)

/-- No additional restriction of the whole parameter graph is
prescribed when the only large tests are the written signed faces. -/
def noParameterGuards : BoundaryPolicy.{u,v} host scope written :=
  fun _ _ => ⟨PEmpty, PEmpty.elim⟩

theorem admitWritten_iff :
    (admitLarge host scope written (noParameterGuards.{u,v} host scope written)).isSome ↔
      LargeTerminal written ∧ (RawType.elaborate host scope written).isSome := by
  rw [admitLarge_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨formed, checked, _⟩
    exact Option.isSome_of_eq_some checked
  · intro checked
    exact ⟨_, (Option.some_get checked).symm, fun impossible => impossible.elim⟩

/-- The actual mixed large field contains the typed source needed to
generate the two guards at each of its checked terminal branches. -/
def acceptedRecipe {p : BoundaryPolicy.{u,v} host scope written} (accepted : AcceptedLarge host scope written p) :
    Recipe host scope written accepted.formed :=
  Recipe.ofDerives ((RawType.elaborate_iff host).mp accepted.native)

def readAcceptedSigned {B : Context.{u}} {p : BoundaryPolicy.{u,v} host scope written}
    (accepted : AcceptedLarge host scope written p) (chart : Map B scope.base) (tokens : List Nat) :
    Option (SelectedIdentity.{u,m} (acceptedRecipe host scope written accepted) chart tokens) :=
  readSigned _ chart tokens

theorem readAcceptedSigned_iff {B : Context.{u}} {p : BoundaryPolicy.{u,v} host scope written}
    (accepted : AcceptedLarge host scope written p) (chart : Map B scope.base) (tokens : List Nat) :
    (readAcceptedSigned.{u,m,v} host scope written accepted chart tokens).isSome ↔
      IdentityTerminal written ∧ (readChoice.{u,m} (acceptedRecipe host scope written accepted) chart tokens).isSome :=
  readSigned_iff _ chart tokens

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {TermSyntax : Type w} (lexical : TypeHost.{u,w} TermSyntax) (translate : RawTerm → TermSyntax)

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

/-- Use the ordinary mixed compiler for source types carrying only
intrinsic large endpoint tests. The actual large record supplies the signed guards
at selected branches through `readAcceptedSigned`. -/
def mixedPolicy
    (ordinary : ∀ (scope : Scope.{u}) (earlier : Stage) (written : RawType),
      Option (OrdinaryCase host lexical translate scope earlier written)) :
    Policy.{u,v,m,w} (C := C) (sorts := sorts) (sortEq := sortEq) (VarLabel := VarLabel) (Token := Token) host lexical translate where
  boundaries scope _ written := noParameterGuards host scope written
  ordinary := ordinary

end Mixed

end
end NatCubical.Glue.Sections.SignatureWrittenLargeBoundaries
