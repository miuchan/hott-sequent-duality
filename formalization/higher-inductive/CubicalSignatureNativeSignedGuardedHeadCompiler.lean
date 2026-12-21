import CubicalSignatureNativeWrittenGuardedHead
import CubicalSignatureNativeRawRepresentedPrefix
import CubicalSignatureNativeRawMemberIdentity
import CubicalSignatureNativePrefixSignedClockSystems

namespace NatCubical.Glue.Sections.SignatureNativeSignedGuardedHeadCompiler

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature)
open SignatureSurface (MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalChartReindex (observeMember)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixEndpointTotals (projection)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativeClockEndpoints (readSign readSign_end)
open RelativeMapHomotopy (endPosition)
open SignatureNativeGuardedCellFilling (pullFace)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawMemberIdentity (SectionRead)
open SignatureNativePrefixCheckedEndpointBoundaries (Clause Evidence Available)
open SignatureNativePrefixDecodedDeclarationCertificates (Requirements)
open SignatureNativeRawGuardedBoundaryFrontend
  (WrittenFace AtFace FaceResolver Compiled checkFace_replays checkFaces compile_replays sectionOnFace)
open SignatureNativeWrittenGuardedHead (result motion install reads_selected)
open SignatureNativeRawTapeCompiler (Resolver Head compile)
open SignatureNativeRawRepresentedPrefix (State resolver compile_expect compile_regular addHead regularResult)

universe u

noncomputable section
set_option maxHeartbeats 1100000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {code left right : RawTerm} (domain : Read host site code)
  (clock : Map scope.base Clock.{u})
  (first : SectionRead domain.tree.evaluate (motion domain) left)
  (last : SectionRead domain.tree.evaluate (motion domain) right)

def face (side : Bool) : Guard scope.base := pullFace (single side) clock

private theorem opposite {d : Nat} (point : scope.base.At d)
    (lo : (face clock false).Holds point) (hi : (face clock true).Holds point) : False := by
  have lower := (single_holds false (clock.apply point)).mp lo
  have upper := (single_holds true (clock.apply point)).mp hi
  have same : endPosition (e := d) false = endPosition true := lower.symm.trans upper
  exact Bool.noConfusion ((readSign_end false).symm.trans ((congrArg readSign same).trans (readSign_end true)))

abbrev written : List (WrittenFace scope.base) := [⟨face clock false, left⟩, ⟨face clock true, right⟩]

private def rightRead : SectionRead domain.tree.evaluate (motion domain) right := by
  classical
  exact if same : left = right then same ▸ first else last

private theorem same_observation {C : Context.{u}} {a b : Map C russellUniverse.{u}}
    {first : MemberAt a} {last : MemberAt b}
    (same : Synthesized.member a first = .member b last) : observeMember first = observeMember last := by
  cases same
  rfl

private theorem native_of_same (same : left = right) : first.value.native = last.value.native := by
  subst right
  have lexical := Option.some.inj (first.value.checked.symm.trans last.value.checked)
  have erased := Option.some.inj (first.value.erased.symm.trans
    ((congrArg Value.eraseCore lexical).trans last.value.erased))
  have observes := same_observation erased
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  apply (Russell.classifyLift (domain.tree.evaluate.endpoint.family X)).ext
  · exact (congrArg (fun map : Morphism site.input site.input => (map.map X).apply point) first.sectionAt).trans
      (congrArg (fun map : Morphism site.input site.input => (map.map X).apply point) last.sectionAt).symm
  · exact (congrArg (fun map => map.apply point) (first.value.observes X)).symm.trans
      ((congrArg (fun map => map.apply ((site.chart X).apply point)) observes).trans
        (congrArg (fun map => map.apply point) (last.value.observes X)))

private theorem right_native : (rightRead domain first last).value.native = last.value.native := by
  classical
  unfold rightRead
  split
  · rename_i same
    subst right
    exact native_of_same domain first last rfl
  · rfl

/-- A two-face head reads the earlier selected operands at their
    written names and restricts the complete native sections. -/
def lookup : FaceResolver (motion := motion domain) (result domain) := fun source => by
  classical
  rcases source with ⟨guard, source⟩
  exact if same : left = source then
    some (same ▸ sectionOnFace domain.tree.evaluate (motion domain) guard first.value first.sectionAt)
  else if same : right = source then
    some (same ▸ sectionOnFace domain.tree.evaluate (motion domain) guard last.value last.sectionAt)
  else none

private abbrev lower := sectionOnFace domain.tree.evaluate (motion domain) (face clock false)
  first.value first.sectionAt

private abbrev upper := sectionOnFace domain.tree.evaluate (motion domain) (face clock true)
  (rightRead domain first last).value (rightRead domain first last).sectionAt

private theorem looks_up_first :
    lookup domain first last ⟨face clock false, left⟩ = some (lower domain clock first) := by
  classical
  simp [lookup, lower]

private theorem looks_up_last :
    lookup domain first last ⟨face clock true, right⟩ = some (upper domain clock first last) := by
  classical
  by_cases same : left = right
  · subst right
    simp [lookup, upper, rightRead]
  · simp [lookup, upper, rightRead, same]

/-- Decide the intersection case by the actual original guards. The two
    signed pullbacks are disjoint at every ambient generalized probe. -/
def corners (a b : Clause (result domain) (motion domain)) :
    Option (Evidence a b) := by
  classical
  exact if disjoint : SignatureNativePrefixCheckedEndpointBoundaries.Disjoint a b then
    some (.disjoint disjoint)
  else none

private theorem has_corner (a b : Clause (result domain) (motion domain))
    (disjoint : SignatureNativePrefixCheckedEndpointBoundaries.Disjoint a b) :
    (corners domain a b).isSome := by
  classical
  simp [corners, disjoint]

variable {a b : MemberAt domain.tree.evaluate.code.name}
  (firstAccepted : host.atMember domain.tree.evaluate.code first.value.lexical = some a)
  (lastAccepted : host.atMember domain.tree.evaluate.code last.value.lexical = some b)

private theorem accepts_conversion {source : RawTerm} (read : SectionRead domain.tree.evaluate (motion domain) source)
    {member : MemberAt domain.tree.evaluate.code.name}
    (chosen : host.atMember domain.tree.evaluate.code read.value.lexical = some member) :
    host.identity.converts read.value.code domain.tree.evaluate.code.name := by
  unfold Host.atMember at chosen
  rw [read.value.erased] at chosen
  exact ((host.identity.member_eq_some read.value.member member).mp chosen).1

include lastAccepted firstAccepted in
private theorem accepts_right :
    host.identity.converts (rightRead domain first last).value.code domain.tree.evaluate.code.name := by
  classical
  unfold rightRead
  split
  · rename_i same
    subst right
    exact accepts_conversion domain first firstAccepted
  · exact accepts_conversion domain last lastAccepted

private abbrev checkedFirst := Clause.ofRead (target := result domain) (face clock false)
  (lower domain clock first).read (accepts_conversion domain first firstAccepted) (lower domain clock first).index

private abbrev checkedLast := Clause.ofRead (target := result domain) (face clock true)
  (upper domain clock first last).read (accepts_right domain first last firstAccepted lastAccepted)
  (upper domain clock first last).index

private theorem pair_disjoint :
    SignatureNativePrefixCheckedEndpointBoundaries.Disjoint (checkedFirst domain clock first firstAccepted)
      (checkedLast domain clock first last firstAccepted lastAccepted) :=
  fun point lo hi => opposite clock point lo hi

private abbrev checkedFaces := [checkedFirst domain clock first firstAccepted,
  checkedLast domain clock first last firstAccepted lastAccepted]

def compiled : Compiled (motion := motion domain) (result domain) (written (left := left) (right := right) clock) where
  checked := checkedFaces domain clock first last firstAccepted lastAccepted
  origins := .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)
  overlap := by
    change (checkedFaces domain clock first last firstAccepted lastAccepted).Pairwise _
    refine .cons ?_ (.cons ?_ .nil)
    · intro selected found
      obtain rfl := List.mem_singleton.mp found
      exact SignatureNativePrefixCheckedEndpointBoundaries.of_disjoint
        (checkedFirst domain clock first firstAccepted)
        (checkedLast domain clock first last firstAccepted lastAccepted)
        (pair_disjoint domain clock first last firstAccepted lastAccepted)
    · intro _ impossible
      cases impossible

abbrev firstIndex : Fin (compiled domain clock first last firstAccepted lastAccepted).checked.length :=
  ⟨0, by change 0 < 2; decide⟩

abbrev lastIndex : Fin (compiled domain clock first last firstAccepted lastAccepted).checked.length :=
  ⟨1, by change 1 < 2; decide⟩

/-- The lower face keeps the original native operand as a whole map. -/
theorem first_boundary_map :
    ((compiled domain clock first last firstAccepted lastAccepted).checked.get
        (firstIndex domain clock first last firstAccepted lastAccepted)).read.native =
      (guardInclusion site.input site.parameter (face clock false)).thenMap first.value.native := rfl

/-- The upper face keeps its own original native operand, including
    when the two written terms have the same spelling. -/
theorem last_boundary_map :
    ((compiled domain clock first last firstAccepted lastAccepted).checked.get
        (lastIndex domain clock first last firstAccepted lastAccepted)).read.native =
      (guardInclusion site.input site.parameter (face clock true)).thenMap last.value.native :=
  congrArg (guardInclusion site.input site.parameter (face clock true)).thenMap (right_native domain first last)

theorem compiles_faces :
    SignatureNativeRawGuardedBoundaryFrontend.compile (result domain) (lookup domain first last)
      (corners domain) (written (left := left) (right := right) clock) =
        some (compiled domain clock first last firstAccepted lastAccepted) := by
  apply compile_replays
  · have lo := checkFace_replays (result domain) _ (lower domain clock first)
      (accepts_conversion domain first firstAccepted)
    have hi := checkFace_replays (result domain) _ (upper domain clock first last)
      (accepts_right domain first last firstAccepted lastAccepted)
    simp only [written, checkFaces, looks_up_first, looks_up_last, Option.bind_eq_bind, Option.bind_some, lo, hi]
    rfl
  · refine .cons ?_ (.cons (by intro _ invalid; cases invalid) .nil)
    intro next included
    cases included with
    | head =>
      exact Or.inr (has_corner domain _ _ (pair_disjoint domain clock first last firstAccepted lastAccepted))
    | tail _ invalid => cases invalid

variable (requirements : Requirements domain.tree domain.leaves)

/-- The actual native constructor needs only the earlier code certificate
    and the two original member reads. Both face tests and the corner
    test are supplied by the raw signed source. -/
def represented := install domain requirements (compiled domain clock first last firstAccepted lastAccepted)

local notation "SignedHead" => represented domain clock first last firstAccepted lastAccepted requirements

theorem reads (side : Bool) (X : (Head.represented SignedHead).next.models.Obj) {d : Nat}
    (point : (site.input.space X.old).At d) (active : (face clock side).Holds ((site.parameter.map X.old).apply point)) :
    X.value.apply point =
      (if side then last.value.native.map X.old else first.value.native.map X.old).apply point := by
  cases side
  · exact reads_selected domain requirements (compiled domain clock first last firstAccepted lastAccepted)
      X ⟨0, by change 0 < 2; decide⟩ point active
  · have onFace := reads_selected domain requirements (compiled domain clock first last firstAccepted lastAccepted)
      X ⟨1, by change 1 < 2; decide⟩ point active
    change X.value.apply point = ((rightRead domain first last).value.native.map X.old).apply point at onFace
    rw [right_native domain first last] at onFace
    exact onFace

variable (native : Resolver B host) (state : native.State site)

def start : State native site :=
  .expect state SignedHead (.regular (native.advance state (.represented SignedHead)))

/-- Dispatch the signed constructor through the ordinary raw entry and
    continue any source suffix at the actual installed site. -/
theorem compiles (rest : RawSignature) :
    compile (resolver native) site (start domain clock first last firstAccepted lastAccepted requirements native state)
      (.decode code :: rest) =
      (compile native (Head.represented SignedHead).bound (native.advance state (.represented SignedHead)) rest).map
        (fun later => addHead native (.represented SignedHead) (regularResult native later)) := by
  change compile (resolver native) site (.expect state SignedHead
    (.regular (native.advance state (.represented SignedHead)))) (.decode code :: rest) = _
  rw [compile_expect native state SignedHead, compile_regular]
  rw [Option.map_map]
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeSignedGuardedHeadCompiler
