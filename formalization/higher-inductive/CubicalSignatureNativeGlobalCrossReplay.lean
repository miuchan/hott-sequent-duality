import CubicalSignatureNativeCompiledBoundaryComparison

namespace NatCubical.Glue.Sections.SignatureNativeGlobalCrossReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause)
open SignatureNativePrefixCheckedBoundaryCech (lexical_reads)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap meet)
open SignatureNativeCompiledBoundaryComparison (Presentation Cross lexical_observation rule_eq)
open SignatureNativeLexicalCechDescent (Checked Replay CornerCover restrictVariable)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureNativeIdentityTranslation (erase_member)

universe u v w

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {written : RawTerm} {code : Map scope.total russellUniverse.{u}}

/-- A global checked source has one rechecker for original faces,
    independent of which clauses meet there. -/
structure Rechecks (original : Checked host scope written code) where
  read : ∀ face : Guard scope.base,
    Checked host (restrictScope scope face) written ((lexicalMap scope face).thenMap code)
  chart : ∀ face, MemberChart (lexicalMap scope face) original.member (read face).member

namespace Rechecks

/-- The native lexical lookup itself supplies the global rechecker
    for an original retained slot. -/
def variableSlot {slot : Nat} (original : Checked host scope (.variable slot) code) : Rechecks original where
  read face := (restrictVariable original face).val
  chart face := (restrictVariable original face).property

end Rechecks

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {site : Site P.paths scope} {declared : RawTerm} {target : Target entry host site declared}
  (original : Checked host scope written target.code.name)

/-- A clause matches the global computation on its own original face.
    Its written term and its selected member may come from another checker. -/
def FaceAgreement (clause : Clause target motion) : Prop :=
  ∀ {d : Nat} (name : scope.total.At d), clause.face.Holds (scope.parameters.apply name) →
    (observeMember original.member).apply name = (observeMember clause.selected).apply name

private theorem observe_same {first next : Map scope.total russellUniverse.{u}} {left : MemberAt first} {right : MemberAt next}
    (same : Synthesized.member first left = .member next right) : observeMember left = observeMember right := by
  cases same
  rfl

/-- Compare a different actual checked spelling with the global
    source. Native conversion fixes the observed member of the clause. -/
theorem checked_comparison (clause : Clause target motion) {otherCode : Map scope.total russellUniverse.{u}}
    (read : Checked host scope clause.written otherCode)
    (agrees : observeMember original.member = observeMember read.member) : FaceAgreement original clause := by
  have actual := Option.some.inj (read.checked.symm.trans clause.read.checked)
  have selected := Option.some.inj (read.erased.symm.trans
    ((congrArg Value.eraseCore actual).trans (erase_member host clause.checked)))
  intro d point _
  exact congrArg (fun map => map.apply point) (agrees.trans (observe_same selected))

/-- If the original written source is itself the clause's source, the
    actual native checker and selected host conversion imply agreement. -/
theorem same_source (clause : Clause target motion) (same : clause.written = written) : FaceAgreement original clause := by
  cases same.symm
  exact checked_comparison original clause original rfl

variable {full : Guard scope.base} {I : Type v} {J : Type w}
  (first : Presentation (motion := motion) target full I) (next : Presentation (motion := motion) target full J)
  (rechecker : Rechecks original)
  (leftAgreement : ∀ i, FaceAgreement original (first.clauses i))
  (rightAgreement : ∀ j, FaceAgreement original (next.clauses j))

private abbrev intersection (i : I) (j : J) := meet (first.clauses i).face (next.clauses j).face

private def leftProjection (i : I) (j : J) :
    Map (restrictScope scope (intersection first next i j)).total (first.patch i).scope.total :=
  ⟨fun point => ⟨point.val, point.property.1⟩, fun _ _ => Subtype.ext rfl⟩

private def rightProjection (i : I) (j : J) :
    Map (restrictScope scope (intersection first next i j)).total (next.patch j).scope.total :=
  ⟨fun point => ⟨point.val, point.property.2⟩, fun _ _ => Subtype.ext rfl⟩

/-- Recheck the one global source at the literal mixed intersection.
    This generates both actual member charts, including their whole
    observations at every generalized corner probe. -/
def corner (i : I) (j : J) : Replay (first.patch i) (next.patch j) where
  scope := restrictScope scope (intersection first next i j)
  left := leftProjection first next i j
  right := rightProjection first next i j
  square := Map.equal_of_apply_eq fun _ => Subtype.ext rfl
  written := written
  code := (lexicalMap scope (intersection first next i j)).thenMap target.code.name
  read := rechecker.read (intersection first next i j)
  leftChart := ⟨rfl, Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply point) (rechecker.chart (intersection first next i j)).observed).trans
      ((leftAgreement i point.val point.property.1).trans
        (congrArg (fun map => map.apply ((leftProjection first next i j).apply point)) ((first.recheck i).original.observed)).symm)⟩
  rightChart := ⟨rfl, Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply point) (rechecker.chart (intersection first next i j)).observed).trans
      ((rightAgreement j point.val point.property.2).trans
        (congrArg (fun map => map.apply ((rightProjection first next i j).apply point)) ((next.recheck j).original.observed)).symm)⟩

/-- The original mixed lexical intersection covers the literal fibre
    product of the two original faces. No selected pairwise read is
    needed beyond the common source and its original face matches. -/
def cross : Cross first next := fun i j => {
  index := PUnit.{u+1}
  replay := fun _ => corner original first next rechecker leftAgreement rightAgreement i j
  covers := fun point => by
    have same : point.val.2.val = point.val.1.val := congrArg Subtype.val point.property
    have active : (next.clauses j).face.Holds (scope.parameters.apply point.val.1.val) :=
      (congrArg (fun name => (next.clauses j).face.Holds (scope.parameters.apply name)) same).mp point.val.2.property
    exact ⟨PUnit.unit, ⟨point.val.1.val, point.val.1.property, active⟩,
      Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext same.symm))⟩ }

/-- A literal common spelling uses determinism of the original checker
    to generate all cross replays, including the selected host conversion. -/
def crossOfSpelling (left : ∀ i, (first.clauses i).written = written)
    (right : ∀ j, (next.clauses j).written = written) : Cross first next :=
  cross original first next rechecker
    (fun i => same_source original (first.clauses i) (left i))
    (fun j => same_source original (next.clauses j) (right j))

/-- A single match of the actual compiled lexical member on the
    whole union guard supplies all the original face matches. -/
theorem face_of_union
    (agrees : observeMember first.lexical = (lexicalMap scope full).thenMap (observeMember original.member)) :
    ∀ i, FaceAgreement original (first.clauses i) := by
  intro i d name active
  let point : (restrictScope scope full).total.At d :=
    ⟨name, (first.cover.visible (scope.parameters.apply name)).mpr ⟨i, active⟩⟩
  exact (congrArg (fun map => map.apply point) agrees).symm.trans
    (lexical_reads first.clauses full first.cover first.recheck first.corners i name active)

/-- Two independently assembled union observations can use the same
    original source even when their own chosen corner spellings differ. -/
def crossOfUnion
    (left : observeMember first.lexical = (lexicalMap scope full).thenMap (observeMember original.member))
    (right : observeMember next.lexical = (lexicalMap scope full).thenMap (observeMember original.member)) :
    Cross first next :=
  cross original first next rechecker (face_of_union original first left) (face_of_union original next right)

include rechecker in
/-- With one actual global rechecker, literal equality of the compiled
    lexical reads is exactly enough to obtain checked cross-corner covers. -/
theorem cross_iff_observations
    (anchored : observeMember first.lexical = (lexicalMap scope full).thenMap (observeMember original.member)) :
    Nonempty (Cross first next) ↔ observeMember first.lexical = observeMember next.lexical := by
  constructor
  · rintro ⟨matched⟩
    exact lexical_observation first next matched
  · intro same
    exact ⟨crossOfUnion original first next rechecker anchored (same.symm.trans anchored)⟩

include rechecker in
/-- The exact native rules follow from the automatic cross-corner
    construction, without a separate pairwise caller-supplied comparison. -/
theorem rule_eq_of_union
    (left : observeMember first.lexical = (lexicalMap scope full).thenMap (observeMember original.member))
    (right : observeMember next.lexical = (lexicalMap scope full).thenMap (observeMember original.member)) :
    first.rule = next.rule :=
  rule_eq first next (crossOfUnion original first next rechecker left right)

end
end NatCubical.Glue.Sections.SignatureNativeGlobalCrossReplay
