import CubicalRussellDirectConnectionPath
import CubicalHomotopyFibre

namespace NatCubical.Glue.Sections.Russell.MovingUa

open BoundSides (CubeSub)

universe u

variable {d : Nat} (A B : RussellCode.{u} d)
variable (path : (pathOfCodes A B).Member (genericCube d))

private theorem classify_reindex_at {n m e : Nat} (type : RussellCode.{u} n)
    (change : Map (representable m) (representable n)) (point : (representable m).At e) :
    (type.reindex change).classify.apply point = type.classify.apply (change.apply point) := by
  change (type.reindex change).reindex (nameMap point) = type.reindex (nameMap (change.apply point))
  exact (type.reindex_compose change (nameMap point)).trans (congrArg type.reindex (nameMap_natural change point))

/-- The restriction of the original code path to its endpoint union is
    the actual patched part, including its chosen Kan composition. -/
theorem part_eq :
    path.value.reindex (uaExtent d).includeFace = uaPart A B := by
  let source := path.value.reindex (uaExtent d).includeFace
  have named : source.classify = (uaPart A B).classify := by
    apply Map.equal_of_apply_eq
    intro e point
    let side := uaSide point
    let name := (uaPartExterior d).apply point
    let endpoint := uaEndpointMap d side
    have sourceNamed : source.reindex endpoint = if side then B else A :=
      (path.value.reindex_compose (uaExtent d).includeFace endpoint).trans
        ((congrArg path.value.reindex (uaEndpoint_include d side)).trans (codePath_end A B path side))
    have assemble (family : Fibrant.{0,u} (uaContext d)) :
        family.classify.apply point = (family.reindex endpoint).classify.apply name := by
      change family.reindex (nameMap point) = (family.reindex endpoint).reindex (nameMap name)
      refine Eq.symm ((family.reindex_compose endpoint (nameMap name)).trans ?_)
      exact congrArg family.reindex ((nameMap_natural endpoint name).trans
        (congrArg nameMap (uaEndpoint_factor point)))
    exact (assemble source).trans
      ((congrArg (fun code : RussellCode.{u} d => code.classify.apply name) (sourceNamed.trans (uaPart_endpoint A B side).symm)).trans
        (assemble (uaPart A B)).symm)
  exact (decodeFibrant_classify source).symm.trans ((congrArg decodeFibrant named).trans (decodeFibrant_classify (uaPart A B)))

abbrev leftMap := (pathToEquivalence A B path).forward
abbrev targetPart := B.reindex (uaPartExterior d)
private abbrev projectPartTarget := B.family.reindexFamilyMap (uaPartExterior d)
private abbrev liftPartTarget := B.family.reindexLift (uaPartExterior d)

private def branchHomotopy (side : Bool) :
    RelativeMapHomotopy (if side then B else A).family.projection B.family.projection := by
  cases side
  · exact
      { line := fun value => B.family.total.restrict ((leftMap A B path).value.apply value) CubeSub.weaken
        lineAt := fun value =>
          (congrArg (fun name => (representable d).restrict name CubeSub.weaken) ((leftMap A B path).over value))
        natural := fun value sub =>
          (restrict_weaken_lift B.family.total ((leftMap A B path).value.apply value) sub).trans
            (congrArg (fun term => B.family.total.restrict term CubeSub.weaken) ((leftMap A B path).value.natural value sub)) }
  · exact B.kan.constantTransportHomotopy

private def lineAtBranch (side : Bool) {e : Nat} (member : (uaPart A B).family.total.At e)
    (selected : uaSide member.1 = side) : (targetPart B).family.total.At (e+1) :=
  let x := uaBranchMember A B side member selected
  let line := (branchHomotopy A B path side).line x
  (liftPartTarget B).lift ((uaContext d).restrict member.1 CubeSub.weaken) line
    (((branchHomotopy A B path side).lineAt x).trans
      ((congrArg (fun name => (representable d).restrict name CubeSub.weaken)
        (uaBranchMember_parameter A B side member selected)).trans
        ((uaPartExterior d).natural member.1 CubeSub.weaken)))

private theorem lineAtBranch_value (side : Bool) {e : Nat} (member : (uaPart A B).family.total.At e)
    (selected : uaSide member.1 = side) :
    (projectPartTarget B).value.apply (lineAtBranch A B path side member selected) =
      (branchHomotopy A B path side).line (uaBranchMember A B side member selected) :=
  (liftPartTarget B).lift_value _ _ _

private theorem lineAtBranch_choice {first next : Bool} {e : Nat} (member : (uaPart A B).family.total.At e)
    (before : uaSide member.1 = first) (after : uaSide member.1 = next) :
    lineAtBranch A B path first member before = lineAtBranch A B path next member after := by
  have same := before.symm.trans after
  cases same
  rfl

private theorem lineAtBranch_natural (side : Bool) {e f : Nat} (member : (uaPart A B).family.total.At e)
    (selected : uaSide member.1 = side) (sub : CubeSub e f) :
    (targetPart B).family.total.restrict (lineAtBranch A B path side member selected) sub.lift =
      lineAtBranch A B path side ((uaPart A B).family.total.restrict member sub) ((uaSide_natural member.1 sub).trans selected) := by
  let moved := (uaPart A B).family.total.restrict member sub
  let sideOf := (uaSide_natural member.1 sub).trans selected
  apply (liftPartTarget B).ext
  · exact restrict_weaken_lift (uaContext d) member.1 sub
  · exact ((projectPartTarget B).value.natural (lineAtBranch A B path side member selected) sub.lift).symm.trans
      ((congrArg (fun point => B.family.total.restrict point sub.lift) (lineAtBranch_value A B path side member selected)).trans
        (((branchHomotopy A B path side).natural (uaBranchMember A B side member selected) sub).trans
          ((congrArg (branchHomotopy A B path side).line (uaBranchMember_natural A B side member selected sub)).trans
            (lineAtBranch_value A B path side moved sideOf).symm)))

/-- A single moving relative map on the endpoint union. Its left branch
    is constant and its right branch is the chosen constant-transport
    homotopy. The branch remains fixed under every substitution. -/
def homotopy : RelativeMapHomotopy (uaPart A B).family.projection (targetPart B).family.projection where
  line member := lineAtBranch A B path (uaSide member.1) member rfl
  lineAt _ := rfl
  natural member sub :=
    (lineAtBranch_natural A B path (uaSide member.1) member rfl sub).trans
      (lineAtBranch_choice A B path ((uaPart A B).family.total.restrict member sub) _ rfl)

private theorem projected_end_of_branch (which side : Bool) {e : Nat}
    (member : (uaPart A B).family.total.At e) (selected : uaSide member.1 = side) :
    (projectPartTarget B).value.apply (((homotopy A B path).atEnd which).value.apply member) =
      ((branchHomotopy A B path side).atEnd which).value.apply (uaBranchMember A B side member selected) := by
  let moved := lineAtBranch A B path side member selected
  change (projectPartTarget B).value.apply ((targetPart B).family.total.restrict
    (lineAtBranch A B path (uaSide member.1) member rfl) (CubeSub.close which)) = _
  refine (congrArg (fun value => (projectPartTarget B).value.apply ((targetPart B).family.total.restrict value (CubeSub.close which)))
    (lineAtBranch_choice A B path member rfl selected)).trans ?_
  exact ((projectPartTarget B).value.natural moved (CubeSub.close which)).symm.trans
    (congrArg (fun value => B.family.total.restrict value (CubeSub.close which)) (lineAtBranch_value A B path side member selected))

theorem projected_start (side : Bool) {e : Nat} (member : (uaPart A B).family.total.At e)
    (selected : uaSide member.1 = side) :
    (projectPartTarget B).value.apply (((homotopy A B path).atEnd false).value.apply member) =
      (uaBranchForward A B (leftMap A B path) side).value.apply (uaBranchMember A B side member selected) := by
  refine (projected_end_of_branch A B path false side member selected).trans ?_
  cases side
  · exact restrict_weaken_close B.family.total _ false
  · exact B.kan.constantTransportHomotopy_start _

theorem projected_finish_left {e : Nat} (member : (uaPart A B).family.total.At e)
    (selected : uaSide member.1 = false) :
    (projectPartTarget B).value.apply (((homotopy A B path).atEnd true).value.apply member) =
      (leftMap A B path).value.apply (uaBranchMember A B false member selected) :=
  (projected_end_of_branch A B path true false member selected).trans
    (restrict_weaken_close B.family.total _ true)

theorem projected_finish_right {e : Nat} (member : (uaPart A B).family.total.At e)
    (selected : uaSide member.1 = true) :
    (projectPartTarget B).value.apply (((homotopy A B path).atEnd true).value.apply member) =
      JoinLine.constantForward B (uaBranchMember A B true member selected) :=
  (projected_end_of_branch A B path true true member selected).trans
    (B.kan.constantTransportHomotopy_finish _)

private theorem target_eq :
    (uaBase B).reindex (uaExtent d).includeFace = targetPart B :=
  B.reindex_compose (uaExterior d) (uaExtent d).includeFace

def targetPartToBase : FamilyMap (targetPart B).family.projection (uaBase B).family.projection
    (uaExtent d).includeFace :=
  (uaBase B).family.realizedMap (uaExtent d).includeFace (congrArg Fibrant.family (target_eq B))

def targetPartLift : (targetPartToBase B).Lift :=
  (uaBase B).family.realizedLift (uaExtent d).includeFace (congrArg Fibrant.family (target_eq B))

theorem targetPartToBase_preserves :
    (targetPartToBase B).Preserves (targetPart B).kan (uaBase B).kan :=
  (uaBase B).realized_preserves (uaExtent d).includeFace (target_eq B).symm

private theorem targetPart_projects {e : Nat} (member : (targetPart B).family.total.At e) :
    (JoinLine.projectTarget B).apply ((targetPartToBase B).value.apply member) =
      (projectPartTarget B).value.apply member := by
  refine Sigma.ext ?_ ?_
  · exact congrArg (uaExterior d).apply ((targetPartToBase B).over member)
  · exact (uaBase B).family.realizedMap_value (uaExtent d).includeFace (congrArg Fibrant.family (target_eq B)) member

/-- At zero the moving patch recovers the literal identity-right
    two-face forward map used by the existing ua. -/
theorem start_eq {e : Nat} (member : (uaPart A B).family.total.At e) :
    (targetPartToBase B).value.apply (((homotopy A B path).atEnd false).value.apply member) =
      (uaPatchedForward A B (leftMap A B path)).apply member := by
  let start := ((homotopy A B path).atEnd false).value.apply member
  apply (B.family.reindexLift (uaExterior d)).ext
  · exact ((targetPartToBase B).over start).trans
      ((congrArg Subtype.val (((homotopy A B path).atEnd false).over member)).trans
        (uaPatchedForward_over A B (leftMap A B path) member).symm)
  · exact (targetPart_projects B start).trans
      ((projected_start A B path (uaSide member.1) member rfl).trans
        ((uaPatchedForward_value A B (leftMap A B path) (uaSide member.1) member rfl).symm))

private def codeIdentification {context : Presheaf.{0}} {first next : Fibrant.{0,u} context} (same : first = next) :
    FamilyMap first.family.projection next.family.projection (Map.identityMap context) := by
  subst next
  exact FamilyMap.identityFamily first.family.projection

private theorem identification_member {context : Presheaf.{0}} {first next : Fibrant.{0,u} context}
    (same : first = next) {e : Nat} (member : first.family.total.At e) :
    HEq ((codeIdentification same).value.apply member).2 member.2 := by
  subst next
  rfl

private theorem second_heq {I : Type} {F : I → Type u} {first next : Sigma F} (same : first = next) :
    HEq first.2 next.2 := by
  subst next
  rfl

def toConnectedPart : FamilyMap (uaPart A B).family.projection
    (path.value.reindex (uaExtent d).includeFace).family.projection (Map.identityMap (uaContext d)) :=
  codeIdentification (part_eq A B path).symm

theorem toConnectedPart_members {e : Nat} (member : (uaPart A B).family.total.At e) :
    HEq ((toConnectedPart A B path).value.apply member).2 member.2 :=
  identification_member (part_eq A B path).symm member

private theorem source_projection {e : Nat} (member : (uaPart A B).family.total.At e)
    (side : Bool) (selected : uaSide member.1 = side) :
    (path.value.family.reindexFamilyMap (uaExtent d).includeFace).value.apply
      ((toConnectedPart A B path).value.apply member) =
    (JoinLine.boundaryInclude A B path side).value.apply (uaBranchMember A B side member selected) := by
  let branch := uaBranchMember A B side member selected
  refine Sigma.ext ?_ ?_
  · have factor := uaEndpoint_factor member.1
    rw [selected] at factor
    exact (congrArg Subtype.val ((toConnectedPart A B path).over member)).trans
      ((congrArg Subtype.val factor.symm).trans
        ((congrArg (cubeMap (CubeSub.close side)).apply (uaBranchMember_parameter A B side member selected).symm).trans
          ((JoinLine.boundaryInclude A B path side).over branch).symm))
  · have memberEq : HEq member.2 branch.2 :=
      (second_heq (uaBranchMember_value A B side member selected)).symm.trans
        ((uaPart A B).family.realizedMap_value (uaEndpointMap d side)
          (congrArg Fibrant.family (uaPart_endpoint A B side)) branch)
    exact (identification_member (part_eq A B path).symm member).trans
      (memberEq.trans (path.value.family.realizedMap_value (cubeMap (CubeSub.close side))
        (congrArg Fibrant.family (codePath_end A B path side)) branch).symm)

/-- At one the moving patch recovers the literal forward map in the
    two-face Glue of the connection-restricted equivalence. -/
theorem finish_eq {e : Nat} (member : (uaPart A B).family.total.At e) :
    (targetPartToBase B).value.apply (((homotopy A B path).atEnd true).value.apply member) =
      ((JoinLine.equivalence A B path).restrictedForward (uaExtent d).asFace).apply
        ((toConnectedPart A B path).value.apply member) := by
  let finish := ((homotopy A B path).atEnd true).value.apply member
  let moved := (toConnectedPart A B path).value.apply member
  apply (B.family.reindexLift (uaExterior d)).ext
  · exact ((targetPartToBase B).over finish).trans
      ((congrArg Subtype.val (((homotopy A B path).atEnd true).over member)).trans
        ((congrArg Subtype.val ((toConnectedPart A B path).over member)).symm.trans
          ((JoinLine.equivalence A B path).restrictedForward_over (uaExtent d).asFace moved).symm))
  · refine (targetPart_projects B finish).trans ?_
    cases selected : uaSide member.1
    · exact (projected_finish_left A B path member selected).trans
        ((JoinLine.forward_on_left A B path (uaBranchMember A B false member selected)).symm.trans
          (congrArg (fun item => (JoinLine.projectTarget B).apply
            ((JoinLine.equivalence A B path).forward.value.apply item))
              (source_projection A B path member false selected).symm))
    · exact (projected_finish_right A B path member selected).trans
        ((JoinLine.forward_on_right A B path (uaBranchMember A B true member selected)).symm.trans
          (congrArg (fun item => (JoinLine.projectTarget B).apply
            ((JoinLine.equivalence A B path).forward.value.apply item))
              (source_projection A B path member true selected).symm))


end NatCubical.Glue.Sections.Russell.MovingUa
