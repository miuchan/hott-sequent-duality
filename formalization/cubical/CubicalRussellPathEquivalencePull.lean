import CubicalRussellPathEquivalence
import CubicalRelativeEquivalenceReindex
import CubicalPresheafLineContractionMap

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u v w

namespace NaturalTypeLine

variable {context : Presheaf.{v}} {base : Presheaf.{w}} (line : NaturalTypeLine base context)
variable (ambient : Fibrant.{v,u} context)
variable {source target : Fibrant.{w,u} base}
variable (atSource : line.endType ambient false = source) (atTarget : line.endType ambient true = target)

theorem includeEndpoint_member (side : Bool) {endpoint : Fibrant.{w,u} base}
    (named : line.endType ambient side = endpoint) {f : Nat} (member : endpoint.family.total.At f) :
    HEq ((line.includeEndpoint ambient side named).value.apply member).2 member.2 := by
  subst endpoint
  rfl

def includeEndpointLift (side : Bool) {endpoint : Fibrant.{w,u} base}
    (named : line.endType ambient side = endpoint) : (line.includeEndpoint ambient side named).Lift := by
  subst endpoint
  exact line.endLift ambient side

section Fibre

variable {f : Nat} (member : target.family.total.At f) {extent : Extent f}
variable (boundary : Data.FibreBoundary (data := Data.fullFibreData (line.equivalenceAt ambient atSource atTarget).forward)
  member extent)

def endpointBoundary :
    LineFibreBoundary ambient.kan (line.line member.1) ((line.includeEndpoint ambient true atTarget).value.apply member) extent := by
  subst source target
  exact line.toLineBoundary ambient member boundary

theorem endpointBoundary_piece {g : Nat} (sub : CubeSub f g) (active : extent.holds sub) :
    (line.endpointBoundary ambient atSource atTarget member boundary).sources.value sub active =
      (line.includeEndpoint ambient false atSource).value.apply (boundary.piece.value sub active) := by
  subst source target
  rfl

theorem endpointBoundary_path {g : Nat} (sub : CubeSub f g) (active : extent.holds sub) :
    (line.endpointBoundary ambient atSource atTarget member boundary).paths.value sub active =
      (line.includeEndpoint ambient true atTarget).value.apply (boundary.path.value sub active) := by
  subst source target
  rfl

variable (allowed : Cofibrations.original.allows extent)

theorem endpointChoice_source :
    let point := (line.equivalenceAt ambient atSource atTarget).fibreExtension.extend member extent True.intro allowed boundary
    (line.includeEndpoint ambient false atSource).value.apply point.piece =
      ((line.endpointBoundary ambient atSource atTarget member boundary).extend
        ((line.includeEndpoint ambient true atTarget).over member) allowed).source := by
  subst source target
  exact line.sourceOf_embedded ambient member (line.extendLine ambient member allowed boundary)

theorem endpointChoice_path :
    let point := (line.equivalenceAt ambient atSource atTarget).fibreExtension.extend member extent True.intro allowed boundary
    (line.includeEndpoint ambient true atTarget).value.apply point.path =
      ((line.endpointBoundary ambient atSource atTarget member boundary).extend
        ((line.includeEndpoint ambient true atTarget).over member) allowed).path := by
  subst source target
  exact line.pathOf_embedded ambient member (line.extendLine ambient member allowed boundary)

end Fibre
end NaturalTypeLine

namespace RelativeEquivalence

variable {old : Presheaf.{v}} {new : Presheaf.{w}}
variable {source target : Fibrant.{v,u} old} (original : RelativeEquivalence source target)
variable (change : Map new old)

def comparisonOver (model : RelativeEquivalence (source.reindex change) (target.reindex change))
    (agrees : ∀ {e : Nat} (member : (source.reindex change).family.total.At e),
      (target.family.reindexFamilyMap change).value.apply (model.forward.value.apply member) =
      original.forward.value.apply ((source.family.reindexFamilyMap change).value.apply member)) :
    Data.GlueComparison (Data.fullFibreData model.forward) (Data.fullFibreData original.forward) change where
  face _ := Iff.rfl
  base := target.family.reindexFamilyMap change
  part := source.family.reindexFamilyMap change
  forward member := agrees member

private theorem model_eq {first next : RelativeEquivalence (source.reindex change) (target.reindex change)}
    (firstMatches : ∀ {e : Nat} (member : (source.reindex change).family.total.At e),
      (target.family.reindexFamilyMap change).value.apply (first.forward.value.apply member) =
      original.forward.value.apply ((source.family.reindexFamilyMap change).value.apply member))
    (nextMatches : ∀ {e : Nat} (member : (source.reindex change).family.total.At e),
      (target.family.reindexFamilyMap change).value.apply (next.forward.value.apply member) =
      original.forward.value.apply ((source.family.reindexFamilyMap change).value.apply member))
    (firstPreserves : (original.comparisonOver change first firstMatches).PreservesFibreExtension
      first.fibreExtension original.fibreExtension)
    (nextPreserves : (original.comparisonOver change next nextMatches).PreservesFibreExtension
      next.fibreExtension original.fibreExtension) : first = next := by
  have maps : first.forward = next.forward := by
    apply FamilyMap.equal_of_value_eq
    intro f member
    apply (target.family.reindexLift change).ext
    · exact (first.forward.over member).trans (next.forward.over member).symm
    · exact (firstMatches member).trans (nextMatches member).symm
  cases first with
  | mk firstMap firstOperation =>
    cases next with
    | mk nextMap nextOperation =>
      change firstMap = nextMap at maps
      cases maps
      have same := (original.comparisonOver change ⟨firstMap, firstOperation⟩ firstMatches).extension_unique
        (target.family.reindexLift change) (source.family.reindexLift change) original.fibreExtension
        firstPreserves nextPreserves
      cases same
      rfl

/-- Exact endpoint projections and selected fibre laws characterize
    the displayed pullback equivalence, including its choices. -/
theorem reindex_eq_of_preserves (model : RelativeEquivalence (source.reindex change) (target.reindex change))
    (agrees : ∀ {e : Nat} (member : (source.reindex change).family.total.At e),
      (target.family.reindexFamilyMap change).value.apply (model.forward.value.apply member) =
      original.forward.value.apply ((source.family.reindexFamilyMap change).value.apply member))
    (keeps : (original.comparisonOver change model agrees).PreservesFibreExtension
      model.fibreExtension original.fibreExtension) :
    model = original.reindex change :=
  original.model_eq change agrees (original.forwardAt_projection change) keeps (original.reindex_preservesExtension change)

end RelativeEquivalence

namespace Russell

variable {d : Nat} (A B : RussellCode.{u} d)
variable (path : (pathOfCodes A B).Member (genericCube d))
variable {e : Nat} (sub : CubeSub d e)

abbrev restrictedSource := russellUniverse.restrict A sub
abbrev restrictedTarget := russellUniverse.restrict B sub

/-- Substitution in a stated code path acts on its actual line cube by
    lifting the signed substitution through the fresh path variable. -/
def restrictCodePath : (pathOfCodes (restrictedSource A sub) (restrictedTarget B sub)).Member (genericCube e) where
  value := russellUniverse.restrict path.value sub.lift
  atLine := rfl
  endpoint side := by
    let next : RussellCode.{u} e := if side then restrictedTarget B sub else restrictedSource A sub
    refine (russellUniverse.compose path.value sub.lift (CubeSub.close side)).trans ?_
    rw [CubeSub.lift_close]
    refine (russellUniverse.compose path.value (CubeSub.close side) sub).symm.trans ?_
    refine (congrArg (fun code => russellUniverse.restrict code sub) (codePath_end A B path side)).trans ?_
    cases side
    · exact (restrictedSource A sub).classify_generic.symm
    · exact (restrictedTarget B sub).classify_generic.symm

theorem representableTypeLine_pull {f : Nat} (name : (representable e).At f) :
    (cubeMap sub.lift).apply ((representableTypeLine e).line name) =
      (representableTypeLine d).line ((cubeMap sub).apply name) := by
  induction name using Quot.ind with
  | mk name => exact congrArg (Quot.mk _) (CubeSub.lift_compose sub name)

private theorem representableEnds_pull (side : Bool) {f : Nat} (name : (representable e).At f) :
    (cubeMap sub.lift).apply (((representableTypeLine e).endMap side).apply name) =
      ((representableTypeLine d).endMap side).apply ((cubeMap sub).apply name) :=
  ((cubeMap sub.lift).natural ((representableTypeLine e).line name) (CubeSub.close side)).symm.trans
    (congrArg (fun site => (representable (d+1)).restrict site (CubeSub.close side)) (representableTypeLine_pull sub name))

private abbrev ambientProjection := path.value.family.reindexFamilyMap (cubeMap sub.lift)

def endpointProjection (side : Bool) :
    FamilyMap (if side then restrictedTarget B sub else restrictedSource A sub).family.projection
      (if side then B else A).family.projection (cubeMap sub) := by
  cases side
  · exact A.family.reindexFamilyMap (cubeMap sub)
  · exact B.family.reindexFamilyMap (cubeMap sub)

private theorem endpointProjection_member (side : Bool) {f : Nat}
    (value : (if side then restrictedTarget B sub else restrictedSource A sub).family.total.At f) :
    HEq ((endpointProjection A B sub side).value.apply value).2 value.2 := by
  cases side <;> rfl

theorem codePathInclude_pull (side : Bool) {f : Nat}
    (value : (if side then restrictedTarget B sub else restrictedSource A sub).family.total.At f) :
    (ambientProjection A B path sub).value.apply ((codePathInclude (restrictedSource A sub) (restrictedTarget B sub)
      (restrictCodePath A B path sub) side).value.apply value) =
    (codePathInclude A B path side).value.apply ((endpointProjection A B sub side).value.apply value) := by
  let old := codePathInclude A B path side
  let new := codePathInclude (restrictedSource A sub) (restrictedTarget B sub) (restrictCodePath A B path sub) side
  let endpoint := endpointProjection A B sub side
  let first := (ambientProjection A B path sub).value.apply (new.value.apply value)
  let next := old.value.apply (endpoint.value.apply value)
  refine Sigma.ext ?_ ?_
  · exact ((ambientProjection A B path sub).over (new.value.apply value)).trans
      ((congrArg (cubeMap sub.lift).apply (new.over value)).trans
        ((representableEnds_pull sub side value.1).trans
          ((congrArg ((representableTypeLine d).endMap side).apply (endpoint.over value).symm).trans
            (old.over (endpoint.value.apply value)).symm)))
  · exact ((representableTypeLine e).includeEndpoint_member (restrictCodePath A B path sub).value side
      (typeLine_end _ _ (restrictCodePath A B path sub) side) value).trans
      (((representableTypeLine d).includeEndpoint_member path.value side (typeLine_end A B path side) (endpoint.value.apply value)).trans
        (endpointProjection_member A B sub side value)).symm

private theorem ambientForward_congr {f : Nat} {first next : (representable (d+1)).At (f+1)}
    {left right : path.value.family.total.At f} (names : first = next) (members : left = right)
    (atFirst : left.1 = (representable (d+1)).restrict first (CubeSub.close false))
    (atNext : right.1 = (representable (d+1)).restrict next (CubeSub.close false)) :
    path.value.kan.lineForward first left atFirst = path.value.kan.lineForward next right atNext := by
  subst next right
  rfl

/-- There is literal commutation of the actual forward transport with
    the two displayed endpoint projections under any name substitution. -/
theorem pathToEquivalence_forward_pull {f : Nat} (value : (restrictedSource A sub).family.total.At f) :
    (endpointProjection A B sub true).value.apply
      ((pathToEquivalence (restrictedSource A sub) (restrictedTarget B sub) (restrictCodePath A B path sub)).forward.value.apply value) =
    (pathToEquivalence A B path).forward.value.apply ((endpointProjection A B sub false).value.apply value) := by
  let path' := restrictCodePath A B path sub
  let source := restrictedSource A sub
  let target := restrictedTarget B sub
  let old := pathToEquivalence A B path
  let new := pathToEquivalence source target path'
  let projection := ambientProjection A B path sub
  let newCap := codePathInclude source target path' false
  let point := ((representableTypeLine e).line value.1)
  let oldSource := (endpointProjection A B sub false).value.apply value
  let oldCap := codePathInclude A B path false
  let output := new.forward.value.apply value
  let targetLift := (representableTypeLine d).includeEndpointLift path.value true (typeLine_end A B path true)
  have sourceEq := codePathInclude_pull A B path sub false value
  have names : (cubeMap sub.lift).apply point = (representableTypeLine d).line oldSource.1 :=
    (representableTypeLine_pull sub value.1).trans
      (congrArg (representableTypeLine d).line ((endpointProjection A B sub false).over value).symm)
  have actualAt : (projection.value.apply (newCap.value.apply value)).1 =
      (representable (d+1)).restrict ((cubeMap sub.lift).apply point) (CubeSub.close false) :=
    (projection.over (newCap.value.apply value)).trans
      ((congrArg (cubeMap sub.lift).apply (newCap.over value)).trans
        ((cubeMap sub.lift).natural point (CubeSub.close false)).symm)
  apply targetLift.ext
  · exact ((endpointProjection A B sub true).over output).trans
      ((congrArg (cubeMap sub).apply (new.forward.over value)).trans
        (((endpointProjection A B sub false).over value).symm.trans (old.forward.over oldSource).symm))
  · refine (codePathInclude_pull A B path sub true output).symm.trans ?_
    refine (congrArg projection.value.apply (pathToEquivalence_transport source target path' value)).trans ?_
    refine (FamilyMap.Preserves.lineForward projection (path.value.reindex_preserves (cubeMap sub.lift))
      point (newCap.value.apply value) (newCap.over value) actualAt).trans ?_
    exact (ambientForward_congr A B path names sourceEq actualAt (oldCap.over oldSource)).trans
      (pathToEquivalence_transport A B path oldSource).symm

abbrev restrictedEquivalence :=
  pathToEquivalence (restrictedSource A sub) (restrictedTarget B sub) (restrictCodePath A B path sub)

/-- The endpoint projection of the restricted path equivalence gives
    the exact diagram of its actual fibre data. -/
def pathEquivalencePullComparison :
    Data.GlueComparison (Data.fullFibreData (restrictedEquivalence A B path sub).forward)
      (Data.fullFibreData (pathToEquivalence A B path).forward) (cubeMap sub) where
  face _ := Iff.rfl
  base := endpointProjection A B sub true
  part := endpointProjection A B sub false
  forward := fun value => pathToEquivalence_forward_pull A B path sub value

/-- Arbitrary name change preserves the selected relative homotopy
    fibre extension, including the entire chosen path. -/
theorem pathToEquivalence_extension_pull :
    (pathEquivalencePullComparison A B path sub).PreservesFibreExtension
      (restrictedEquivalence A B path sub).fibreExtension (pathToEquivalence A B path).fibreExtension := by
  intro f base extent active nextActive allowed boundary
  let source := restrictedSource A sub
  let target := restrictedTarget B sub
  let pulled := restrictCodePath A B path sub
  let compare := pathEquivalencePullComparison A B path sub
  let projection := ambientProjection A B path sub
  let oldLine := representableTypeLine d
  let newLine := representableTypeLine e
  let oldCap := codePathInclude A B path true
  let newCap := codePathInclude source target pulled true
  let oldSource := codePathInclude A B path false
  let newSource := codePathInclude source target pulled false
  let projectedBase := compare.base.value.apply base
  let projected := compare.mapFibreBoundary boundary
  let leftAt := typeLine_end source target pulled false
  let rightAt := typeLine_end source target pulled true
  let oldLeftAt := typeLine_end A B path false
  let oldRightAt := typeLine_end A B path true
  let newBoundary := newLine.endpointBoundary pulled.value leftAt rightAt base boundary
  let oldBoundary := oldLine.endpointBoundary path.value oldLeftAt oldRightAt projectedBase projected
  let preserves : projection.Preserves pulled.value.kan path.value.kan := path.value.reindex_preserves (cubeMap sub.lift)
  let mapped := projection.mapLineFibreBoundary preserves newBoundary
  have lineNames : (cubeMap sub.lift).apply (newLine.line base.1) = oldLine.line projectedBase.1 :=
    (representableTypeLine_pull sub base.1).trans
      (congrArg oldLine.line (compare.base.over base).symm)
  have targets : projection.value.apply (newCap.value.apply base) = oldCap.value.apply projectedBase :=
    codePathInclude_pull A B path sub true base
  have boundaries : HEq mapped oldBoundary := by
    apply LineFibreBoundary.heq_fields lineNames targets rfl
    · intro g further before after
      exact (congrArg projection.value.apply (newLine.endpointBoundary_piece pulled.value leftAt rightAt
        base boundary further before)).trans
        ((codePathInclude_pull A B path sub false (boundary.piece.value further before)).trans
          (oldLine.endpointBoundary_piece path.value oldLeftAt oldRightAt projectedBase projected further after).symm)
    · intro g further before after
      exact (congrArg projection.value.apply (newLine.endpointBoundary_path pulled.value leftAt rightAt
        base boundary further before)).trans
        ((codePathInclude_pull A B path sub true (boundary.path.value further before)).trans
          (oldLine.endpointBoundary_path path.value oldLeftAt oldRightAt projectedBase projected further after).symm)
  let newAt := newCap.over base
  let prevAt := oldCap.over projectedBase
  let newPoint := newBoundary.extend newAt allowed
  let oldPoint := oldBoundary.extend prevAt allowed
  have compares : HEq (projection.mapLineFibrePoint preserves newPoint) oldPoint :=
    (heq_of_eq (FamilyMap.Preserves.extendLineFibre projection preserves newAt newBoundary allowed)).trans
      (LineFibreBoundary.extend_congr lineNames targets rfl boundaries (projection.endpointAt newAt) prevAt allowed allowed)
  let first := (restrictedEquivalence A B path sub).fibreExtension.extend base extent active allowed boundary
  let next := (pathToEquivalence A B path).fibreExtension.extend projectedBase extent nextActive allowed projected
  have sources : oldSource.value.apply (compare.part.value.apply first.piece) = oldSource.value.apply next.piece :=
    (codePathInclude_pull A B path sub false first.piece).symm.trans
      ((congrArg projection.value.apply (newLine.endpointChoice_source pulled.value leftAt rightAt base boundary allowed)).trans
        ((LineFibrePoint.source_heq lineNames targets compares).trans
          (oldLine.endpointChoice_source path.value oldLeftAt oldRightAt projectedBase projected allowed).symm))
  have paths : oldCap.value.apply (compare.base.value.apply first.path) = oldCap.value.apply next.path :=
    (codePathInclude_pull A B path sub true first.path).symm.trans
      ((congrArg projection.value.apply (newLine.endpointChoice_path pulled.value leftAt rightAt base boundary allowed)).trans
        ((LineFibrePoint.path_heq lineNames targets compares).trans
          (oldLine.endpointChoice_path path.value oldLeftAt oldRightAt projectedBase projected allowed).symm))
  apply Prod.ext
  · apply (oldLine.includeEndpointLift path.value false oldLeftAt).ext
    · exact (compare.part.over first.piece).trans
        ((congrArg (cubeMap sub).apply first.pieceAt).trans
          ((compare.base.over base).symm.trans next.pieceAt.symm))
    · exact sources
  · apply (oldLine.includeEndpointLift path.value true oldRightAt).ext
    · exact (compare.base.over first.path).trans
        ((congrArg (cubeMap sub).apply first.pathAt).trans
          (((cubeMap sub).natural base.1 CubeSub.weaken).symm.trans
            ((congrArg (fun parameter => (representable d).restrict parameter CubeSub.weaken)
              (compare.base.over base).symm).trans next.pathAt.symm)))
    · exact paths


/-- The path-to-equivalence operation commutes strictly with every actual
    name substitution, including the selected fibre operations. -/
theorem pathToEquivalence_pull :
    restrictedEquivalence A B path sub = (pathToEquivalence A B path).reindex (cubeMap sub) :=
  (pathToEquivalence A B path).reindex_eq_of_preserves (cubeMap sub)
    (restrictedEquivalence A B path sub) (pathToEquivalence_forward_pull A B path sub)
    (pathToEquivalence_extension_pull A B path sub)


end Russell

end NatCubical.Glue.Sections
