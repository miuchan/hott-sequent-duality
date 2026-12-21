import CubicalSignatureNativeLocalBoundaryPresentation
import CubicalSignatureNativeCompiledAttachmentTower

namespace NatCubical.Glue.Sections.SignatureNativeWrittenBoundarySubstitution

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureKaposiKovacsRecursiveBasedReplay (ValueReplay)
open SignatureMemberConversionReplay (ConversionReplay member_replays)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixCheckedEndpointBoundaries (Target ValueRead Clause LexicalAgree)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativePrefixResolutionDescent (Guard Cover enter)
open SignatureNativeGuardedCellFilling (pullFace inclusion)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativePrefixCheckedBoundaryCech (FaceCheck)
open SignatureNativeGlobalCrossReplay (Rechecks)
open SignatureNativePrefixSignedCornerCharts (restrictScope)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureNativePrefixGuardedCellAttachment (attached base oldLeg newLeg includeGuard guardValue)
open SignatureNativePrefixCellAttachment (descend glue ext)
open SignatureNativePrefixRecursiveCellTower (Move)
open SignatureNativeCompiledAttachmentTower (rawAttached seedLeg cellLeg)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {old next : Scope.{u}}
  {firstSite : Site P.paths old} {nextSite : Site P.paths next}
  (move : ScopeChange old next)

/-- The actual native arity map reads both the external substitution
    and its independently given lexical scope chart. -/
structure SiteChange (firstSite : Site P.paths old) (nextSite : Site P.paths next) where
  arity : Morphism nextSite.input firstSite.input
  parameter : ∀ X, (arity.map X).thenMap (firstSite.parameter.map X) = (nextSite.parameter.map X).thenMap move.base
  lexical : ∀ X, (nextSite.chart X).thenMap move.rename.change = (arity.map X).thenMap (firstSite.chart X)

namespace SiteChange

variable {move} (sites : SiteChange move firstSite nextSite)

abbrev movedFace (_ : SiteChange move firstSite nextSite) (face : Guard old.base) := pullFace face move.base

/-- Reindex a face using its original external condition, while
    preserving the entire native input and motion. -/
def onGuard (face : Guard old.base) :
    Morphism (onFace nextSite (sites.movedFace face)).input (onFace firstSite face).input where
  map X := ⟨fun point => ⟨(sites.arity.map X).apply point.val, by
    change face.Holds ((firstSite.parameter.map X).apply ((sites.arity.map X).apply point.val))
    exact (congrArg (fun map => map.apply point.val) (sites.parameter X)).symm ▸ point.property⟩,
    fun point sub => Subtype.ext ((sites.arity.map X).natural point.val sub)⟩
  natural f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) (sites.arity.natural f))
  preserves f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) (sites.arity.preserves f))

theorem onGuard_inclusion (face : Guard old.base) :
    (sites.onGuard face).thenMap (guardInclusion firstSite.input firstSite.parameter face) =
      (guardInclusion nextSite.input nextSite.parameter (sites.movedFace face)).thenMap sites.arity := rfl

theorem onGuard_chart (face : Guard old.base) (X : P.models.Obj) :
    ((onFace nextSite (sites.movedFace face)).chart X).thenMap move.rename.change =
      ((sites.onGuard face).map X).thenMap ((onFace firstSite face).chart X) :=
  congrArg ((guardInclusion nextSite.input nextSite.parameter (sites.movedFace face)).map X).thenMap (sites.lexical X)

theorem cover {I : Type v} {full : Guard old.base} {faces : I → Guard old.base} (covered : Cover full faces) :
    Cover (sites.movedFace full) (fun i => sites.movedFace (faces i)) :=
  ⟨fun point => covered.visible (move.base.apply point)⟩

end SiteChange

section Recheck

variable {move} (sites : SiteChange move firstSite nextSite)
variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
variable {source target : Host.{u}} {declared : RawTerm} (original : Target entry source firstSite declared)
variable {shifted : Term next.total russellUniverse.{u}}
  (accepted : RawTerm.code target next (term move.rename.index declared) = some shifted)
  (names : shifted.name = move.rename.change.thenMap original.code.name)

/-- The checked declaration retains the original result index after
    the actual arity substitution. -/
def movedTarget : Target entry target nextSite (term move.rename.index declared) where
  code := shifted
  checked := accepted
  index := sites.arity.thenMap original.index
  names X :=
    (congrArg (nextSite.chart X).thenMap names).trans
      ((congrArg (fun map => map.thenMap original.code.name) (sites.lexical X)).trans
        (congrArg (sites.arity.map X).thenMap (original.names X)))

variable {accepted names}

/-- Actual rechecked lexical data and the pulled native read of one clause. -/
structure ClauseAlong (piece : Clause original motion) where
  read : ValueRead motion target (onFace nextSite (sites.movedFace piece.face)) (term move.rename.index piece.written)
  selected : MemberAt shifted.name
  checked : target.atMember shifted read.lexical = some selected
  observed : MemberChart move.rename.change piece.selected selected
  native : read.native = (sites.onGuard piece.face).thenMap piece.read.native

namespace ClauseAlong

variable {sites original} {piece : Clause original motion}
    (check : ClauseAlong (target := target) (shifted := shifted) sites original piece)

def clause (accepted : RawTerm.code target next (term move.rename.index declared) = some shifted)
    (names : shifted.name = move.rename.change.thenMap original.code.name) :
    Clause (movedTarget sites original accepted names) motion where
  face := sites.movedFace piece.face
  written := term move.rename.index piece.written
  read := check.read
  selected := check.selected
  checked := check.checked
  atIndex := by
    exact (congrArg (fun map => map.thenMap (projection entry motion)) check.native).trans
      ((congrArg (sites.onGuard piece.face).thenMap piece.atIndex).trans
        (congrArg (fun map => map.thenMap original.index) (sites.onGuard_inclusion piece.face)))

end ClauseAlong

variable (converts : ConversionReplay source.identity target.identity)

include converts names in
theorem recheckClause (piece : Clause original motion)
    (values : ValueReplay source target move piece.written (term move.rename.index piece.written)) :
    Nonempty (ClauseAlong (target := target) (shifted := shifted) sites original piece) := by
  obtain ⟨value, valueAt, chart⟩ := values piece.read.lexical piece.read.checked
  obtain ⟨_, erased, core⟩ := SignatureFormedValueReplay.coreReads.erase chart _ piece.read.erased
  cases core with
  | @member _ newCode _ newMember members =>
    have conversion := piece.checked
    unfold Host.atMember at conversion
    rw [piece.read.erased] at conversion
    obtain ⟨member, converted, observed⟩ := member_replays source.identity target.identity converts
      move.rename.change members names conversion
    let read : ValueRead motion target (onFace nextSite (sites.movedFace piece.face)) (term move.rename.index piece.written) := {
      lexical := value
      checked := valueAt
      code := newCode
      member := newMember
      erased := erased
      native := (sites.onGuard piece.face).thenMap piece.read.native
      observes X :=
        (congrArg ((onFace nextSite (sites.movedFace piece.face)).chart X).thenMap members.observed).trans
          ((congrArg (fun map => map.thenMap (observeMember piece.read.member)) (sites.onGuard_chart piece.face X)).trans
            (congrArg ((sites.onGuard piece.face).map X).thenMap (piece.read.observes X))) }
    refine ⟨⟨read, member, ?_, observed, rfl⟩⟩
    unfold Host.atMember
    rw [erased]
    exact converted

end Recheck

section Presentation

variable {move} (sites : SiteChange move firstSite nextSite)
variable {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
variable {source target : Host.{u}} {declared : RawTerm} {original : Target entry source firstSite declared}
variable {full : Guard old.base} {I : Type v} (system : Presentation (motion := motion) original full I)

private theorem original_overlap (i j : I) : LexicalAgree (system.clauses i) (system.clauses j) := by
  intro d point first later
  let left := SignatureNativePrefixCheckedBoundaryCech.lexical_reads system.clauses full system.cover system.recheck
    system.corners i point first
  let right := SignatureNativePrefixCheckedBoundaryCech.lexical_reads system.clauses full system.cover system.recheck
    system.corners j point later
  exact left.symm.trans right

namespace SiteChange

private theorem active_at_original (face : Guard old.base) {d : Nat} (point : next.total.At d)
    (active : (sites.movedFace face).Holds (next.parameters.apply point)) :
    face.Holds (old.parameters.apply (move.rename.change.apply point)) :=
  (congrArg (fun map => map.apply point) move.parameters) ▸ active

/-- The pulled lexical guard keeps its complete moved point and the
    original active condition. -/
def lexicalGuard (face : Guard old.base) :
    Map (restrictScope next (sites.movedFace face)).total (restrictScope old face).total where
  apply point := ⟨move.rename.change.apply point.val, active_at_original sites face point.val point.property⟩
  natural point sub := Subtype.ext (move.rename.change.natural point.val sub)

end SiteChange

/-- A transported presentation keeps the actual declarations and
    independent rechecks of each written clause, at the pulled code. -/
structure WrittenAlong where
  code : Term next.total russellUniverse.{u}
  codeAt : RawTerm.code target next (term move.rename.index declared) = some code
  names : code.name = move.rename.change.thenMap original.code.name
  reads : ∀ i, ClauseAlong (target := target) (shifted := code) sites original (system.clauses i)

namespace WrittenAlong

variable {sites system} (written : WrittenAlong (target := target) sites system)

abbrev declaredTarget := movedTarget sites original written.codeAt written.names
abbrev clauses (i : I) := (written.reads i).clause written.codeAt written.names

abbrev cover : Cover (sites.movedFace full) (fun i => (written.clauses i).face) := sites.cover system.cover

theorem overlaps (i j : I) : LexicalAgree (written.clauses i) (written.clauses j) := by
  intro d point first later
  have originalHere := original_overlap system i j (move.rename.change.apply point)
    (SiteChange.active_at_original sites _ point first) (SiteChange.active_at_original sites _ point later)
  exact (congrArg (fun map => map.apply point) (written.reads i).observed.observed).trans
    (originalHere.trans (congrArg (fun map => map.apply point) (written.reads j).observed.observed).symm)

variable (localReads : ∀ i, Rechecks (FaceCheck.originalRead (written.clauses i)))

/-- The unchanged written address system determines all target corners
    from rechecks on their actual new faces. -/
def presentation : Presentation (motion := motion) written.declaredTarget (sites.movedFace full) I :=
  SignatureNativeLocalBoundaryPresentation.generateOfLexical written.clauses localReads
    (sites.movedFace full) written.cover written.overlaps

theorem reads_face (i : I) :
    (enter nextSite.parameter written.cover i).thenMap (written.presentation localReads).rule.boundary =
      (sites.onGuard (system.clauses i).face).thenMap (system.clauses i).read.native :=
  (SignatureNativePrefixCheckedBoundaryCech.reads (written.presentation localReads).clauses (sites.movedFace full)
    (written.presentation localReads).cover (written.presentation localReads).recheck (written.presentation localReads).corners i).trans
    (written.reads i).native

/-- Compiling the pulled written clauses preserves the whole native
    boundary on the new guard, including every original face read. -/
theorem native_boundary :
    (written.presentation localReads).rule.boundary = (sites.onGuard full).thenMap system.rule.boundary := by
  apply SignatureNativePrefixResolutionDescent.ext nextSite.parameter written.cover
  intro i
  refine (reads_face written localReads i).trans ?_
  have original := SignatureNativePrefixCheckedBoundaryCech.reads system.clauses full system.cover system.recheck system.corners i
  refine (congrArg (sites.onGuard (system.clauses i).face).thenMap original.symm).trans ?_
  apply Morphism.ext
  funext X
  exact Map.equal_of_apply_eq fun _ => rfl

/-- The complete lexical member is the pulled original observation,
    measured at every cube of the actual new lexical guard. -/
theorem lexical_boundary :
    observeMember (written.presentation localReads).lexical =
      (sites.lexicalGuard full).thenMap (observeMember system.lexical) := by
  apply Map.equal_of_apply_eq
  intro d point
  let moved := written.presentation localReads
  obtain ⟨i, active⟩ := (written.cover.visible (next.parameters.apply point.val)).mp point.property
  have originalActive := SiteChange.active_at_original sites _ point.val active
  have first := SignatureNativePrefixCheckedBoundaryCech.lexical_reads moved.clauses (sites.movedFace full)
    moved.cover moved.recheck moved.corners i point.val active
  have last := SignatureNativePrefixCheckedBoundaryCech.lexical_reads system.clauses full system.cover system.recheck
    system.corners i (move.rename.change.apply point.val) originalActive
  exact first.trans ((congrArg (fun map => map.apply point.val) (written.reads i).observed.observed).trans last.symm)

private theorem attaches (X : P.models.Obj) :
    (guardValue (written.presentation localReads).rule X).thenMap (oldLeg system.rule X) =
      (includeGuard (written.presentation localReads).rule X).thenMap ((sites.arity.map X).thenMap (newLeg system.rule X)) := by
  have moved := congrArg (fun map => (map.map X).thenMap (oldLeg system.rule X)) (native_boundary written localReads)
  have reads := congrArg ((sites.onGuard full).map X).thenMap
    (glue (includeGuard system.rule X) (guardValue system.rule X))
  have face := congrArg (fun map => (map.map X).thenMap (newLeg system.rule X)) (sites.onGuard_inclusion full)
  exact moved.trans (reads.trans face)

/-- The actual compiled attachment transports over the same declared
    result family. It keeps the seed and uses the given map on the cell. -/
def attachmentMap (X : P.models.Obj) :
    Move (rawAttached (written.presentation localReads).rule X) (rawAttached system.rule X) where
  val := descend (includeGuard (written.presentation localReads).rule X) (guardValue (written.presentation localReads).rule X)
    (oldLeg system.rule X) ((sites.arity.map X).thenMap (newLeg system.rule X)) (attaches written localReads X)
  property := ext (includeGuard (written.presentation localReads).rule X) (guardValue (written.presentation localReads).rule X) rfl rfl

theorem attachment_seed (X : P.models.Obj) :
    (seedLeg (written.presentation localReads).rule X).thenDo (attachmentMap written localReads X) = seedLeg system.rule X := rfl

theorem attachment_cell (X : P.models.Obj) :
    (newLeg (written.presentation localReads).rule X).thenMap (attachmentMap written localReads X).val =
      (sites.arity.map X).thenMap (newLeg system.rule X) := rfl

section NativeFaceChecks

variable {AdmitFace : ∀ {larger smaller : Context.{u}}, Map larger smaller → Prop}
  (external : Kernel target target AdmitFace) (converts : ConversionReplay target.identity target.identity)
  (applications : ApplicationReads target target AdmitFace)
  (faces : ∀ face : Guard next.base, AdmitFace (inclusion face))

/-- Use the ordinary target recursive rechecker on the canonical face
    restrictions. No independent target corner comparisons are needed. -/
def presentationRecursive : Presentation (motion := motion) written.declaredTarget (sites.movedFace full) I :=
  written.presentation (SignatureNativeLocalBoundaryPresentation.recursiveRechecks written.clauses
    converts external applications faces)

theorem recursive_boundary :
    (presentationRecursive written external converts applications faces).rule.boundary =
      (sites.onGuard full).thenMap system.rule.boundary :=
  native_boundary written (SignatureNativeLocalBoundaryPresentation.recursiveRechecks written.clauses
    converts external applications faces)

end NativeFaceChecks

end WrittenAlong

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (external : Kernel source target Admits) (converts : ConversionReplay source.identity target.identity)
  (applications : ApplicationReads source target Admits) (admitted : Admits move.base)

/-- The public recursive checked-term rules generate all the moved
    declarations and clauses from the same actual two-zone substitution. -/
def recheckWritten : WrittenAlong (target := target) sites system := by
  have replay := (rechecks converts external applications declared move admitted).code
  let checked := replay original.code original.checked
  let cert := Classical.choose_spec checked
  let moved := Classical.choose checked
  have reads (i : I) : Nonempty (ClauseAlong (target := target) (shifted := moved) sites original (system.clauses i)) :=
    recheckClause sites original (names := cert.2) (converts := converts) (system.clauses i)
      (rechecks converts external applications (system.clauses i).written move admitted)
  exact ⟨moved, cert.1, cert.2, fun i => Classical.choice (reads i)⟩

end Presentation

end
end NatCubical.Glue.Sections.SignatureNativeWrittenBoundarySubstitution
