import CubicalSignatureNativeLexicalCechDescent
import CubicalSignatureNativePrefixCheckedEndpointBoundaries
import CubicalSignatureNativeIdentityTranslation

namespace NatCubical.Glue.Sections.SignatureNativePrefixCheckedBoundaryCech

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (MemberAt)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause LexicalAgree native_agreement)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap restrictSite meet meet_holds)
open SignatureNativePrefixResolutionDescent (Guard Cover Overlap enter)
open SignatureNativePrefixGuardedEndpoints (Rule compileBoundary boundary_reads)
open SignatureNativeLexicalCechDescent (Atlas Patch CornerCover Replay Checked restrictVariable restrictVariable_value)
open SignatureLexicalChartReindex (observeMember MemberChart)
open SignatureNativeIdentityTranslation (erase_member)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {declared : RawTerm} {target : Target entry host site declared}

/-- Recheck a written face in its actual lexical guard context. Carry
    the selected decoded member of the original checked clause as well. -/
structure FaceCheck (clause : Clause target motion) where
  written : RawTerm
  read : Checked host (restrictScope scope clause.face) written ((lexicalMap scope clause.face).thenMap target.code.name)
  original : MemberChart (lexicalMap scope clause.face) clause.selected read.member

namespace FaceCheck

variable (clause : Clause target motion)

private theorem retag_member {first next : RawTerm} (read : Checked host scope first target.code.name) (same : first = next) :
    (show Checked host scope next target.code.name from same ▸ read).member = read.member := by
  cases same
  rfl

private theorem retag_value {first next : RawTerm} (read : Checked host scope first target.code.name) (same : first = next) :
    (show Checked host scope next target.code.name from same ▸ read).value = read.value := by
  cases same
  rfl

/-- Record the actual host conversion as an exact erased selected member
    at the original declared result code. -/
def originalRead : Checked host scope clause.written target.code.name :=
  ⟨clause.read.lexical, clause.read.checked, clause.selected, erase_member host clause.checked⟩

/-- Restriction rechecks the original retained slot without adding a
    new coordinate or moving its lexical position. -/
def retainedVariable (slot : Nat) (same : clause.written = .variable slot) : FaceCheck clause :=
  let old : Checked host scope (.variable slot) target.code.name := same ▸ originalRead clause
  let localRead := restrictVariable old clause.face
  ⟨.variable slot, localRead.val, by
    have before : old.member = clause.selected := retag_member (originalRead clause) same
    exact before ▸ localRead.property⟩

theorem variable_exact (slot : Nat) (same : clause.written = .variable slot) :
    (FaceCheck.retainedVariable clause slot same).read.value = clause.read.lexical.weaken (lexicalMap scope clause.face) := by
  let old : Checked host scope (.variable slot) target.code.name := same ▸ originalRead clause
  have value : old.value = clause.read.lexical := retag_value (originalRead clause) same
  exact (restrictVariable_value old clause.face).trans (congrArg (fun value => value.weaken (lexicalMap scope clause.face)) value)

end FaceCheck

variable {I : Type v} (clauses : I → Clause target motion) (full : Guard scope.base)
  (cover : Cover full (fun i => (clauses i).face)) (recheck : ∀ i, FaceCheck (clauses i))

private abbrev UnionScope := restrictScope scope full
private abbrev unionCode := (lexicalMap scope full).thenMap target.code.name

/-- Restriction of a lexical face into the written union guard does
    not alter its original argument or any retained scope coordinates. -/
def lexicalEnter (i : I) : Map (restrictScope scope (clauses i).face).total (UnionScope full).total where
  apply point := ⟨point.val, (cover.visible (scope.parameters.apply point.val)).mpr ⟨i, point.property⟩⟩
  natural _ _ := Subtype.ext rfl

def patches (i : I) : Patch (host := host) (unionCode (target := target) full) where
  scope := restrictScope scope (clauses i).face
  change := lexicalEnter clauses full cover i
  written := (recheck i).written
  read := (recheck i).read


section MixedCorners

/-- Two actual external covers restrict to a cover of the mixed corner
    by their literal pairwise CCHM intersections. -/
theorem crossCover {K : Context.{u}} {J₀ J₁ : Type u} {left right : Guard K}
    {leftFaces : J₀ → Guard K} {rightFaces : J₁ → Guard K}
    (old : Cover left leftFaces) (next : Cover right rightFaces) :
    Cover (meet left right) (fun ij : J₀ × J₁ => meet (leftFaces ij.1) (rightFaces ij.2)) where
  visible point := by
    constructor
    · intro inside
      obtain ⟨i, first⟩ := (old.visible point).mp ((meet_holds left right point).mp inside).1
      obtain ⟨j, second⟩ := (next.visible point).mp ((meet_holds left right point).mp inside).2
      exact ⟨(i, j), (meet_holds (leftFaces i) (rightFaces j) point).mpr ⟨first, second⟩⟩
    · rintro ⟨⟨i, j⟩, active⟩
      obtain ⟨first, second⟩ := (meet_holds (leftFaces i) (rightFaces j) point).mp active
      exact (meet_holds left right point).mpr ⟨(old.visible point).mpr ⟨i, first⟩, (next.visible point).mpr ⟨j, second⟩⟩

variable (i j : I)

/-- The written mixed corner of two face clauses. -/
abbrev cornerFace := meet (clauses i).face (clauses j).face

variable {J : Type u} (refinements : J → Guard scope.base) (split : Cover (cornerFace clauses i j) refinements)

/-- The first corner projection preserves the entire original lexical name. -/
def refinementLeft (k : J) : Map (restrictScope scope (refinements k)).total (restrictScope scope (clauses i).face).total :=
  ⟨fun point => ⟨point.val, ((split.visible (scope.parameters.apply point.val)).mpr ⟨k, point.property⟩).1⟩,
    fun _ _ => Subtype.ext rfl⟩

/-- The second corner projection keeps that same original name. -/
def refinementRight (k : J) : Map (restrictScope scope (refinements k)).total (restrictScope scope (clauses j).face).total :=
  ⟨fun point => ⟨point.val, ((split.visible (scope.parameters.apply point.val)).mpr ⟨k, point.property⟩).2⟩,
    fun _ _ => Subtype.ext rfl⟩

/-- On a refined original corner only the common typed check and exact
    transport of the two actual selected members remain to be supplied. -/
structure RefinedRead (k : J) where
  written : RawTerm
  code : Map (restrictScope scope (refinements k)).total russellUniverse.{u}
  read : Checked host (restrictScope scope (refinements k)) written code
  left : MemberChart (refinementLeft clauses i j refinements split k) (recheck i).read.member read.member
  right : MemberChart (refinementRight clauses i j refinements split k) (recheck j).read.member read.member

variable (selected : ∀ k, RefinedRead clauses recheck i j refinements split k)

private def replayAt (k : J) : Replay (patches clauses full cover recheck i) (patches clauses full cover recheck j) where
  scope := restrictScope scope (refinements k)
  left := refinementLeft clauses i j refinements split k
  right := refinementRight clauses i j refinements split k
  square := Map.equal_of_apply_eq fun _ => Subtype.ext rfl
  written := (selected k).written
  code := (selected k).code
  read := (selected k).read
  leftChart := (selected k).left
  rightChart := (selected k).right

/-- The original refined face charts jointly cover the actual fibre
    product of the two lexical faces, derived from their external cover. -/
def refinedCornerCover : CornerCover (patches clauses full cover recheck i) (patches clauses full cover recheck j) where
  index := J
  replay := replayAt clauses full cover recheck i j refinements split selected
  covers := fun point => by
    have same : point.val.2.val = point.val.1.val := congrArg Subtype.val point.property
    have right : (clauses j).face.Holds (scope.parameters.apply point.val.1.val) :=
      (congrArg (fun value => (clauses j).face.Holds (scope.parameters.apply value)) same).mp point.val.2.property
    obtain ⟨k, active⟩ := (split.visible (scope.parameters.apply point.val.1.val)).mp ⟨point.val.1.property, right⟩
    exact ⟨k, ⟨point.val.1.val, active⟩, Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext same.symm))⟩

end MixedCorners

variable (corners : ∀ i j, CornerCover (patches clauses full cover recheck i) (patches clauses full cover recheck j))

/-- Level zero is jointly onto by the original guard cover. The model
    can supply arbitrarily many independently checked refinements of
    the literal mixed corner between any two reached charts. -/
def atlas : Atlas (patches clauses full cover recheck) where
  covers := fun point => by
    obtain ⟨i, found⟩ := (cover.visible (scope.parameters.apply point.val)).mp point.property
    exact ⟨i, ⟨point.val, found⟩, Subtype.ext rfl⟩
  overlaps := corners

/-- The original union profile carries one actual decoded member,
    determined by its checked face and mixed-corner reads. -/
def lexicalBoundary : MemberAt (unionCode (target := target) full) :=
  (atlas clauses full cover recheck corners).member

theorem lexical_reads (i : I) {d : Nat} (name : scope.total.At d)
    (active : (clauses i).face.Holds (scope.parameters.apply name)) :
    (observeMember (lexicalBoundary clauses full cover recheck corners)).apply
      ⟨name, (cover.visible (scope.parameters.apply name)).mpr ⟨i, active⟩⟩ =
      (observeMember (clauses i).selected).apply name :=
  let point : (restrictScope scope (clauses i).face).total.At d := ⟨name, active⟩
  (congrArg (fun map => map.apply point) (Atlas.member_reads (patches clauses full cover recheck) (atlas clauses full cover recheck corners) i).observed).symm.trans
    (congrArg (fun map => map.apply point) (recheck i).original.observed)

include corners in
theorem lexical_corner (i j : I) : LexicalAgree (clauses i) (clauses j) := by
  intro d name left right
  exact (lexical_reads clauses full cover recheck corners i name left).symm.trans
    (lexical_reads clauses full cover recheck corners j name right)

private abbrev pieces (i : I) := (clauses i).read.native

include corners in
private theorem overlaps : Overlap site.parameter (pieces clauses) :=
  fun i j X {_} point left right => native_agreement (lexical_corner clauses full cover recheck corners i j) X point left right

/-- Compile the same original guarded declaration by native gluing of
    its selected face morphisms. No further native overlap law is needed. -/
def rule : Rule entry motion :=
  compileBoundary site.parameter target.index cover (pieces clauses) (overlaps clauses full cover recheck corners)
    (fun i => (clauses i).atIndex)

theorem reads (i : I) :
    (enter site.parameter cover i).thenMap (rule clauses full cover recheck corners).boundary = (clauses i).read.native :=
  boundary_reads site.parameter target.index cover (pieces clauses) (overlaps clauses full cover recheck corners)
    (fun i => (clauses i).atIndex) i

/-- Read the whole native boundary at the original lexical site. The
    equality holds as a map, so includes every mixed substitution. -/
theorem native_observation (X : P.models.Obj) :
    ((rule clauses full cover recheck corners).boundary.map X).thenMap (Russell.classifyTotal (entry.family X)).value =
      ((restrictSite site full).chart X).thenMap (observeMember (lexicalBoundary clauses full cover recheck corners)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let name := (site.chart X).apply point.val
  have chart : scope.parameters.apply name = (site.parameter.map X).apply point.val :=
    congrArg (fun map => map.apply point.val) (site.over X)
  obtain ⟨i, active⟩ := (cover.visible ((site.parameter.map X).apply point.val)).mp point.property
  let lexical : (clauses i).face.Holds (scope.parameters.apply name) := (congrArg (clauses i).face.Holds chart).mpr active
  have chosen := congrArg (fun map => (Russell.classifyTotal (entry.family X)).value.apply ((map.map X).apply ⟨point.val, active⟩))
    (reads clauses full cover recheck corners i)
  exact chosen.trans (((clauses i).observes X point.val active).trans
    (lexical_reads clauses full cover recheck corners i name lexical).symm)

end
end NatCubical.Glue.Sections.SignatureNativePrefixCheckedBoundaryCech
