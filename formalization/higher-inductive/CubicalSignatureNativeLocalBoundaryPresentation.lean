import CubicalSignatureKaposiKovacsRecursiveConstructorReplay

namespace NatCubical.Glue.Sections.SignatureNativeLocalBoundaryPresentation

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause LexicalAgree)
open SignatureNativeLexicalCechDescent (Checked CornerCover)
open SignatureNativePrefixResolutionDescent (Guard Cover enter)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap)
open SignatureNativePrefixCheckedBoundaryCech (FaceCheck patches cornerFace RefinedRead refinedCornerCover refinementLeft refinementRight)
open SignatureNativeCompiledBoundaryComparison (Presentation)
open SignatureNativeGlobalCrossReplay (Rechecks)
open SignatureLexicalChartReindex (observeMember member_name_of_observe)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {declared : RawTerm} {target : Target entry host site declared}
  {I : Type v} (clauses : I → Clause target motion)
  (rechecker : ∀ i, Rechecks (FaceCheck.originalRead (clauses i)))

/-- Each actual clause is rechecked in its original spelling on its
    own face, at the same pulled declared result code. -/
def faceChecks (i : I) : FaceCheck (clauses i) :=
  ⟨(clauses i).written, (rechecker i).read (clauses i).face, (rechecker i).chart (clauses i).face⟩

abbrev localRead (i : I) (face : Guard scope.base) :=
  (rechecker i).read face

private theorem local_observes (i : I) (face : Guard scope.base)
    {d : Nat} (point : (restrictScope scope face).total.At d) :
    (observeMember (localRead clauses rechecker i face).member).apply point =
      (observeMember (clauses i).selected).apply point.val :=
  congrArg (fun map => map.apply point) ((rechecker i).chart face).observed

variable (i j : I)

/-- Both independent native reads have this same declared code on
    the intersection. Equality compares their entire typed names. -/
def CornerEquality : Prop :=
  (localRead clauses rechecker i (cornerFace clauses i j)).member.term.name =
    (localRead clauses rechecker j (cornerFace clauses i j)).member.term.name

theorem corner_of_observation
    (same : observeMember (localRead clauses rechecker i (cornerFace clauses i j)).member =
      observeMember (localRead clauses rechecker j (cornerFace clauses i j)).member) :
    CornerEquality clauses rechecker i j :=
  member_name_of_observe _ _ same

theorem corner_observation (same : CornerEquality clauses rechecker i j) :
    observeMember (localRead clauses rechecker i (cornerFace clauses i j)).member =
      observeMember (localRead clauses rechecker j (cornerFace clauses i j)).member :=
  congrArg (fun name => name.thenMap (Russell.decoded.reindexFamilyMap
    ((lexicalMap scope (cornerFace clauses i j)).thenMap target.code.name)).value) same

/-- A kernel comparison of the two actual checked outputs is a
    sufficient typed corner equation, independently of the raw terms. -/
theorem corner_of_core_equality
    (same : (localRead clauses rechecker i (cornerFace clauses i j)).value.eraseCore =
      (localRead clauses rechecker j (cornerFace clauses i j)).value.eraseCore) :
    CornerEquality clauses rechecker i j := by
  let left := localRead clauses rechecker i (cornerFace clauses i j)
  let right := localRead clauses rechecker j (cornerFace clauses i j)
  have core := Option.some.inj (left.erased.symm.trans (same.trans right.erased))
  exact congrArg (fun member => member.term.name) (eq_of_heq (SignatureSurface.Synthesized.member.inj core).2)

/-- These are exactly the old pointwise compatibility judgments, now
    read as equalities of two successful, independently typed terms. -/
theorem corner_iff_lexical : CornerEquality clauses rechecker i j ↔ LexicalAgree (clauses i) (clauses j) := by
  constructor
  · intro same d name first next
    let point : (restrictScope scope (cornerFace clauses i j)).total.At d := ⟨name, first, next⟩
    exact (local_observes clauses rechecker i (cornerFace clauses i j) point).symm.trans
      ((congrArg (fun map => map.apply point) (corner_observation clauses rechecker i j same)).trans
        (local_observes clauses rechecker j (cornerFace clauses i j) point))
  · intro compatible
    apply corner_of_observation clauses rechecker i j
    apply Map.equal_of_apply_eq
    intro d point
    exact (local_observes clauses rechecker i (cornerFace clauses i j) point).trans
      ((compatible point.val point.property.1 point.property.2).trans
        (local_observes clauses rechecker j (cornerFace clauses i j) point).symm)

private abbrev single (_ : PUnit.{u+1}) := cornerFace clauses i j

private theorem literalCover : Cover (cornerFace clauses i j) (single clauses i j) :=
  ⟨fun _ => ⟨fun active => ⟨PUnit.unit, active⟩, fun ⟨_, active⟩ => active⟩⟩

private def refinedRead (same : CornerEquality clauses rechecker i j) (k : PUnit.{u+1}) :
    RefinedRead clauses (faceChecks clauses rechecker) i j (single clauses i j) (literalCover clauses i j) k where
  written := (clauses i).written
  code := (lexicalMap scope (cornerFace clauses i j)).thenMap target.code.name
  read := localRead clauses rechecker i (cornerFace clauses i j)
  left := ⟨rfl, Map.equal_of_apply_eq fun point =>
    (local_observes clauses rechecker i (cornerFace clauses i j) point).trans
      (local_observes clauses rechecker i (clauses i).face
        ((refinementLeft clauses i j (single clauses i j) (literalCover clauses i j) k).apply point)).symm⟩
  right := ⟨rfl, Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply point) (corner_observation clauses rechecker i j same)).trans
      ((local_observes clauses rechecker j (cornerFace clauses i j) point).trans
        (local_observes clauses rechecker j (clauses j).face
          ((refinementRight clauses i j (single clauses i j) (literalCover clauses i j) k).apply point)).symm)⟩

variable (full : Guard scope.base) (cover : Cover full (fun i => (clauses i).face))

def generatedCorner (same : CornerEquality clauses rechecker i j) :
    CornerCover (patches clauses full cover (faceChecks clauses rechecker) i)
      (patches clauses full cover (faceChecks clauses rechecker) j) :=
  refinedCornerCover clauses full cover (faceChecks clauses rechecker) i j (single clauses i j)
    (literalCover clauses i j) (refinedRead clauses rechecker i j same)

theorem selectedSpelling (same : CornerEquality clauses rechecker i j) :
    ((generatedCorner clauses rechecker i j full cover same).replay PUnit.unit).written = (clauses i).written := rfl

variable (same : ∀ i j, CornerEquality clauses rechecker i j)

/-- Generate the complete presentation from local checked spellings
    and their typed pair equations at the actual intersections. -/
def generate : Presentation (motion := motion) target full I where
  clauses := clauses
  cover := cover
  recheck := faceChecks clauses rechecker
  corners i j := generatedCorner clauses rechecker i j full cover (same i j)

def generateOfLexical (compatible : ∀ i j, LexicalAgree (clauses i) (clauses j)) :
    Presentation (motion := motion) target full I :=
  generate clauses rechecker full cover (fun i j => (corner_iff_lexical clauses rechecker i j).mpr (compatible i j))

section Recursive

open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureKaposiKovacsRecursiveConstructorReplay (boundaryRechecks)
open SignatureNativeGuardedCellFilling (inclusion)

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Admits)
  (applications : ApplicationReads host host Admits)
  (admitted : ∀ face : Guard scope.base, Admits (inclusion face))

/-- Run the full recursive native rechecker separately on each
    original clause at every reached guard, retaining its spelling. -/
def recursiveRechecks (i : I) : Rechecks (FaceCheck.originalRead (clauses i)) :=
  boundaryRechecks converts external applications (FaceCheck.originalRead (clauses i)) admitted

def generateRecursive (compatible : ∀ i j, LexicalAgree (clauses i) (clauses j)) :
    Presentation (motion := motion) target full I :=
  generateOfLexical clauses (recursiveRechecks clauses converts external applications admitted) full cover compatible

end Recursive

theorem lexical_reads {d : Nat} (name : scope.total.At d) (active : (clauses i).face.Holds (scope.parameters.apply name)) :
    (observeMember (generate clauses rechecker full cover same).lexical).apply
        ⟨name, (cover.visible (scope.parameters.apply name)).mpr ⟨i, active⟩⟩ =
      (observeMember (clauses i).selected).apply name :=
  SignatureNativePrefixCheckedBoundaryCech.lexical_reads clauses full cover (faceChecks clauses rechecker)
    (fun i j => generatedCorner clauses rechecker i j full cover (same i j)) i name active

theorem reads :
    (enter site.parameter cover i).thenMap (generate clauses rechecker full cover same).rule.boundary = (clauses i).read.native :=
  SignatureNativePrefixCheckedBoundaryCech.reads clauses full cover (faceChecks clauses rechecker)
    (fun i j => generatedCorner clauses rechecker i j full cover (same i j)) i

end
end NatCubical.Glue.Sections.SignatureNativeLocalBoundaryPresentation
