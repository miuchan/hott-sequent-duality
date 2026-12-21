import CubicalSignatureNativePrefixGuardedEndpointLimits
import CubicalSignatureNativePrefixEndpointPathNames

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpoints

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths Diagram)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixEndpointPathNames (Request Naming)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (endpoint constant applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry} {rule : Rule entry motion}
  (names : Naming entry motion) {X Y : Model rule} (f : Arrow X Y)

private abbrev path := P f.old

private theorem path_end {S T : Context.{u}} (name : Map S T) (side : Bool) :
    (applyPaths name).thenMap (endpoint T side) = (endpoint S side).thenMap name :=
  Map.equal_of_apply_eq fun point => name.natural point (CubeSub.close side)

private theorem path_constant {S T : Context.{u}} (name : Map S T) :
    (constant S).thenMap (applyPaths name) = name.thenMap (constant T) :=
  Map.equal_of_apply_eq fun point => (name.natural point CubeSub.weaken).symm

/-- Fill the path request for the arbitrary result family with the old
    constructor as source and the entire target value on the moving arity. -/
def pathRequest : Request entry f.old (rule.input.space (path f).apex) where
  base := rule.result.map (path f).apex
  cap := (rule.input.change (path f).left).thenMap X.value
  full := (rule.input.motion f.old).thenMap (applyPaths Y.value)
  cap_over := (congrArg (rule.input.change (path f).left).thenMap X.over).trans
    (rule.result.natural (path f).left).symm
  full_over := (congrArg (fun map => (rule.input.motion f.old).thenMap (applyPaths map)) Y.over).trans
    (rule.result.preserves f.old).symm
  starts := (congrArg (rule.input.motion f.old).thenMap (path_end Y.value false)).trans
    ((congrArg (fun map => map.thenMap Y.value) (rule.input.motion_lower f.old)).trans
      (congrArg (rule.input.change (path f).left).thenMap f.preserves.symm))

private abbrev pathValue := names.value f.old (pathRequest f)

theorem pathValue_full :
    (pathValue names f).thenMap (motion.value f.old) = (rule.input.motion f.old).thenMap (applyPaths Y.value) :=
  names.atFull f.old (pathRequest f)

private theorem pathValue_boundary :
    (rule.includeGuard.map (path f).apex).thenMap (pathValue names f) = rule.boundary.map (path f).apex := by
  apply Map.equal_of_apply_eq
  intro d point
  apply names.ext f.old
  · exact (congrArg (fun map => map.apply point.val) (names.atBase f.old (pathRequest f))).trans
      (congrArg (fun map => (map.map (path f).apex).apply point) rule.describes).symm
  · have sourceRead := congrArg (fun map => map.apply point.val) (names.atCap f.old (pathRequest f))
    let read := (rule.guard.change (path f).left).apply point
    exact sourceRead.trans ((congrArg (fun map => map.apply read) X.onBoundary).trans
      (congrArg (fun map => map.apply point) (rule.boundary.natural (path f).left)).symm)
  · have fullRead := congrArg (fun map => map.apply point.val) (pathValue_full names f)
    let read := (rule.guard.motion f.old).apply point
    exact fullRead.trans ((congrArg (fun map => map.apply read) Y.onBoundary).trans
      (congrArg (fun map => map.apply point) (rule.boundary.preserves f.old)).symm)

/-- The new actual apex model still satisfies the original guard. -/
def pathModel : Model rule :=
  ⟨(path f).apex, pathValue names f, names.atBase f.old (pathRequest f), pathValue_boundary names f⟩

def pathLeft : Arrow (pathModel names f) X :=
  ⟨(path f).left, names.atCap f.old (pathRequest f)⟩

def pathRight : Arrow (pathModel names f) Y where
  old := (path f).right
  preserves := (congrArg (pathValue names f).thenMap (motion.upper f.old)).symm.trans
    ((congrArg (fun map => map.thenMap (endpoint _ true)) (pathValue_full names f)).trans
      ((congrArg (rule.input.motion f.old).thenMap (path_end Y.value true)).trans
        (congrArg (fun map => map.thenMap Y.value) (rule.input.motion_upper f.old))))

private theorem graph_index :
    (X.value.thenMap (entry.change (path f).graph).value).thenMap (entry.family (path f).apex).family.projection =
      ((rule.input.change (path f).graph).thenMap (pathValue names f)).thenMap (entry.family (path f).apex).family.projection :=
  (congrArg X.value.thenMap ((projection entry motion).natural (path f).graph).symm).trans
    ((congrArg (fun map => map.thenMap (D.change (path f).graph)) X.over).trans
      ((rule.result.natural (path f).graph).trans
        (congrArg (rule.input.change (path f).graph).thenMap (names.atBase f.old (pathRequest f))).symm))

private theorem graph_cap :
    (X.value.thenMap (entry.change (path f).graph).value).thenMap (entry.change (path f).left).value =
      ((rule.input.change (path f).graph).thenMap (pathValue names f)).thenMap (entry.change (path f).left).value := by
  have onOutput := (entry.map_comp (path f).graph (path f).left).symm.trans
    ((congrArg (fun move => (entry.change move).value) (path f).graph_left).trans (entry.map_id X.old))
  have onInput := (rule.input.change_comp (path f).graph (path f).left).symm.trans
    ((congrArg (fun move => rule.input.change move) (path f).graph_left).trans (rule.input.change_id X.old))
  exact (congrArg X.value.thenMap onOutput).trans
    ((congrArg (fun map => map.thenMap X.value) onInput).symm.trans
      (congrArg (rule.input.change (path f).graph).thenMap (names.atCap f.old (pathRequest f))).symm)

private theorem graph_full :
    (X.value.thenMap (entry.change (path f).graph).value).thenMap (motion.value f.old) =
      ((rule.input.change (path f).graph).thenMap (pathValue names f)).thenMap (motion.value f.old) :=
  (congrArg X.value.thenMap (motion.graph f.old)).trans
    ((congrArg (fun map => map.thenMap (constant _)) f.preserves).trans
      ((congrArg (rule.input.change f.old).thenMap (path_constant Y.value)).symm.trans
        ((congrArg (fun map => map.thenMap (applyPaths Y.value)) (rule.input.motion_graph f.old)).symm.trans
          (congrArg (rule.input.change (path f).graph).thenMap (pathValue_full names f)).symm)))

def pathGraph : Arrow X (pathModel names f) where
  old := (path f).graph
  preserves := Map.equal_of_apply_eq fun point => names.ext f.old
    (congrArg (fun map => map.apply point) (graph_index names f))
    (congrArg (fun map => map.apply point) (graph_cap names f))
    (congrArg (fun map => map.apply point) (graph_full names f))

/-- Both path legs and the constant graph are strict. All native
    carrier path data below the new constructor are retained literally. -/
def diagram : Diagram (earlierCarrier rule) f where
  apex := pathModel names f
  left := pathLeft names f
  right := pathRight names f
  graph := pathGraph names f
  graph_left := Arrow.ext (path f).graph_left
  graph_right := Arrow.ext (path f).graph_right
  marked := (path f).marked
  jointKan := (path f).jointKan
  indexLine := (path f).indexLine
  totalLine := (path f).totalLine
  index_lower := (path f).index_lower
  index_upper := (path f).index_upper
  index_graph := (path f).index_graph
  total_lower := (path f).total_lower
  total_upper := (path f).total_upper
  total_graph := (path f).total_graph
  projects := (path f).projects
  read := (path f).read
  read_index := (path f).read_index
  read_left := (path f).read_left
  read_line := (path f).read_line
  ext := (path f).ext

section Prefix

variable {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion) (names : Naming entry motion) (fibres : TerminalFibres rule old.terminal.obj)
  (base : old.Supported D) (output : EndpointSupport old entry)

/-- Adjoin a guarded value on an arbitrary supported result family.
    The original native fibration and mark classes are inherited, and
    naming supplies the whole actual path lift. -/
def adjoin : Prefix B where
  models := category rule
  carrier := earlierCarrier rule
  paths f := diagram names f
  Fibration f := old.Fibration f.old
  Marked f := old.Marked f.old
  coreMarked marked := old.coreMarked marked
  coreFib fib := old.coreFib fib
  identityMarked model := old.identityMarked model.old
  composeFib first next := old.composeFib first next
  composeMarked first next := old.composeMarked first next
  isoMarked inverse := old.isoMarked ⟨inverse.inv.old,
    congrArg Arrow.old inverse.forward_inv, congrArg Arrow.old inverse.inv_forward⟩
  markedFib marked := old.markedFib marked
  terminal := extendTerminal rule old.terminal fibres
  terminalFib model := old.terminalFib model.old
  pullback a b fib :=
    let chosen := old.pullback a.old b.old fib
    ⟨⟨chosenPullback a b chosen.1.cone (regularSupport base output a.old b.old fib),
      chosen.1.atIndex, chosen.1.atTotal⟩, chosen.2⟩
  markedPullback a b marked :=
    let chosen := old.markedPullback a.old b.old marked
    ⟨⟨chosenPullback a b chosen.val.cone (markedPreserved base output a.old b.old marked),
      chosen.val.atIndex, chosen.val.atTotal⟩, chosen.property⟩
  rightFib f := old.rightFib f.old
  leftMarked f := old.leftMarked f.old

end Prefix
end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedEndpoints
