import CubicalSignatureMemberIdentityProofSubstitution
import CubicalSignatureNativeAlgebraTelescope
import CubicalHomotopyFibre

namespace NatCubical.Glue.Sections.SignatureNativeCheckedMemberPath

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context MemberIdentity Arguments)
open SignatureSurface (Term MemberAt SectionAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeAlgebraTelescope (CheckedMemberIdentity)

universe u

noncomputable section

section Along

variable {A X : Context.{u}} (identity : MemberIdentity A) (base : Map X A)
variable (proof : Map X (Russell.decodeFibrant identity.code).family.total)
variable (over : ∀ {d} (point : X.At d), (proof.apply point).1 = base.apply point)

private abbrev decoded := proof.thenMap identity.proofDecode

include over in
theorem decoded_parameter {d : Nat} (point : X.At d) :
    ((decoded identity proof).apply point).1 = base.apply point :=
  (identity.proof_decode_parameter (proof.apply point)).trans (over point)

/-- Read the whole original proof in the ambient family, over the
    specified base map. No path induction or choice of fillers is used. -/
def homotopyAlong : RelativeMapHomotopy base identity.ambient.family.projection where
  line point := ((decoded identity proof).apply point).2.value
  lineAt point := ((decoded identity proof).apply point).2.atLine.trans
    (congrArg (fun parameter => A.restrict parameter CubeSub.weaken) (decoded_parameter identity base proof over point))
  natural point sub := congrArg (fun (member : identity.line.displayed.total.At _) => member.2.value)
    ((decoded identity proof).natural point sub)

theorem line_reads {d : Nat} (point : X.At d) :
    (homotopyAlong identity base proof over).line point =
      (identity.proofDecode.apply (proof.apply point)).2.value := rfl

theorem endpoints (side : Bool) :
    ((homotopyAlong identity base proof over).atEnd side).value = base.thenMap (identity.line.endpoint side) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (((decoded identity proof).apply point).2.endpoint side).trans
    (congrArg (identity.line.endpoint side).apply (decoded_parameter identity base proof over point))

end Along

section Member

variable {A X : Context.{u}} (identity : MemberIdentity A)

def homotopy (proof : MemberAt identity.code) : RelativeMapHomotopy (Map.identityMap A) identity.ambient.family.projection :=
  homotopyAlong identity (Map.identityMap A) proof.term.name proof.atParameter

theorem homotopy_end (proof : MemberAt identity.code) (side : Bool) :
    ((homotopy identity proof).atEnd side).value = if side then identity.next else identity.first := by
  cases side <;> exact endpoints identity (Map.identityMap A) proof.term.name proof.atParameter _

/-- A proof selected in the strictly substituted code gives the same
    ambient path above the prescribed original parameter. -/
def homotopyFromPullback (base : Map X A) (proof : MemberAt (base.thenMap identity.code)) :
    RelativeMapHomotopy base identity.ambient.family.projection :=
  homotopyAlong identity base (proof.term.name.thenMap (SignatureLexical.decodedMap base identity.code).value)
    (fun point => ((SignatureLexical.decodedMap base identity.code).over (proof.term.name.apply point)).trans
      (congrArg base.apply (proof.atParameter point)))

theorem homotopyFromPullback_end (base : Map X A) (proof : MemberAt (base.thenMap identity.code)) (side : Bool) :
    ((homotopyFromPullback identity base proof).atEnd side).value =
      base.thenMap (if side then identity.next else identity.first) := by
  cases side <;> exact endpoints identity base _
    (fun point => ((SignatureLexical.decodedMap base identity.code).over (proof.term.name.apply point)).trans
      (congrArg base.apply (proof.atParameter point))) _

end Member

/-- The original raw member identity formation and the independent
    recheck of the written proof at precisely that code. -/
structure CheckedProof (host : Host.{u}) (scope : Scope.{u}) (annotation lower upper proof : RawTerm) where
  code : Term scope.total russellUniverse.{u}
  codeAt : RawTerm.code host scope (.memberIdentity annotation lower upper) = some code
  member : MemberAt code.name
  memberAt : (RawTerm.elaborate host scope proof).bind (host.atMember code) = some member

namespace CheckedProof

variable {host : Host.{u}} {scope : Scope.{u}} {annotation lower upper proof : RawTerm}

def read (host : Host.{u}) (scope : Scope.{u}) (annotation lower upper proof : RawTerm) :
    Option (CheckedProof host scope annotation lower upper proof) := do
  let code ← (RawTerm.code host scope (.memberIdentity annotation lower upper)).attach
  let member ← ((RawTerm.elaborate host scope proof).bind (host.atMember code.val)).attach
  return ⟨code.val, code.property, member.val, member.property⟩

variable (selected : CheckedProof host scope annotation lower upper proof)

theorem replays : read host scope annotation lower upper proof = some selected := by
  unfold read
  rw [Option.attach_eq_some _ ⟨selected.code, selected.codeAt⟩]
  change (Option.attach _).bind _ = _
  rw [Option.attach_eq_some _ ⟨selected.member, selected.memberAt⟩]
  exact congrArg some (by cases selected; rfl)

def identity : CheckedMemberIdentity host scope annotation lower upper selected.code :=
  CheckedMemberIdentity.ofRead selected.codeAt

def proofMember : MemberAt selected.identity.meaning.code :=
  let same : selected.code.name = selected.identity.meaning.code :=
    congrArg Term.name selected.identity.code_exact
  same ▸ selected.member

def path : RelativeMapHomotopy (Map.identityMap scope.total) selected.identity.meaning.ambient.family.projection :=
  homotopy selected.identity.meaning selected.proofMember

theorem path_end (side : Bool) :
    (selected.path.atEnd side).value =
      (if side then selected.identity.upper.term.name else selected.identity.lower.term.name) := by
  cases side <;> exact homotopy_end selected.identity.meaning selected.proofMember _

theorem path_cube {d : Nat} (point : scope.total.At d) :
    selected.path.line point =
      (selected.identity.meaning.proofDecode.apply (selected.proofMember.term.name.apply point)).2.value := rfl

end CheckedProof

end
end NatCubical.Glue.Sections.SignatureNativeCheckedMemberPath
