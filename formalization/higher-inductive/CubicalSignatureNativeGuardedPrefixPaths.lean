import CubicalSignatureNativePrefixPaths

namespace NatCubical.Glue.Sections.SignatureNativeGuardedPrefixPaths

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellModels (Rule Model Arrow category forget)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativePrefixPaths (Index Total Diagram Name Paths)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint constant applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)}

abbrev extendedCarrier (rule : Rule carrier) := (forget rule).comp carrier

/-- The whole arity and guard evaluate on the actual path in the preceding prefix. -/
structure Evaluation (rule : Rule carrier) {X Y : C.Obj} {f : C.Hom X Y} (p : Diagram carrier f) where
  arityPath : Map (rule.arity.space p.apex) (paths (rule.arity.space Y))
  arity_lower : arityPath.thenMap (endpoint (rule.arity.space Y) false) =
    (rule.arity.change p.left).thenMap (rule.arity.change f)
  arity_upper : arityPath.thenMap (endpoint (rule.arity.space Y) true) = rule.arity.change p.right
  arity_index : arityPath.thenMap (applyPaths (rule.index Y)) =
    (rule.index p.apex).thenMap p.indexLine
  arity_graph : (rule.arity.change p.graph).thenMap arityPath =
    (rule.arity.change f).thenMap (constant (rule.arity.space Y))
  guardPath : Map (faceContext (rule.arity.face p.apex)) (paths (faceContext (rule.arity.face Y)))
  guard_arity : guardPath.thenMap (applyPaths (inclusion (rule.arity.face Y))) =
    (inclusion (rule.arity.face p.apex)).thenMap arityPath
  guard_value : guardPath.thenMap (applyPaths (rule.boundary Y)) =
    (rule.boundary p.apex).thenMap p.totalLine

private theorem pathEndpoint {S T : Context.{u}} (f : Map S T) (side : Bool) :
    (applyPaths f).thenMap (endpoint T side) = (endpoint S side).thenMap f :=
  Map.equal_of_apply_eq fun point => f.natural point (CubeSub.close side)

private theorem pathConstant {S T : Context.{u}} (f : Map S T) :
    (constant S).thenMap (applyPaths f) = f.thenMap (constant T) :=
  Map.equal_of_apply_eq fun point => (f.natural point CubeSub.weaken).symm

variable {rule : Rule carrier} {X Y : Model rule}

private abbrev low {f : C.Hom X.old Y.old} (p : Diagram carrier f) :
    Map (rule.arity.space p.apex) (Total (carrier.obj X.old)) :=
  (rule.arity.change p.left).thenMap X.value

private abbrev whole {f : C.Hom X.old Y.old} {p : Diagram carrier f} (ev : Evaluation rule p) :
    Map (rule.arity.space p.apex) (paths (Total (carrier.obj Y.old))) :=
  ev.arityPath.thenMap (applyPaths Y.value)

private theorem lower_guard {f : C.Hom X.old Y.old} (p : Diagram carrier f) :
    (inclusion (rule.arity.face p.apex)).thenMap (low (X := X) p) =
      (rule.boundary p.apex).thenMap (carrier.map p.left).total.value :=
  (congrArg (fun arrow => arrow.thenMap X.value) (rule.arity.guardMap_inclusion p.left)).symm.trans
    ((congrArg (rule.arity.guardMap p.left).thenMap X.onBoundary).trans (rule.boundary_natural p.left).symm)

private theorem whole_guard {f : C.Hom X.old Y.old} {p : Diagram carrier f} (ev : Evaluation rule p) :
    (inclusion (rule.arity.face p.apex)).thenMap (whole (Y := Y) (X := X) ev) =
      (rule.boundary p.apex).thenMap p.totalLine :=
  (congrArg (fun arrow => arrow.thenMap (applyPaths Y.value)) ev.guard_arity.symm).trans
    ((congrArg (fun arrow => ev.guardPath.thenMap (applyPaths arrow)) Y.onBoundary).trans ev.guard_value)

section Construction

variable (h : Arrow X Y) {p : Diagram carrier h.old} (ev : Evaluation rule p)

private def valueName : Name (carrier.map h.old) (carrier.map p.left) p.indexLine (rule.arity.space p.apex) where
  index := rule.index p.apex
  value := low (X := X) p
  line := whole (Y := Y) (X := X) ev
  over := (congrArg (rule.arity.change p.left).thenMap X.over).trans (rule.index_natural p.left).symm
  starts := (congrArg ev.arityPath.thenMap (pathEndpoint Y.value false)).trans
    ((congrArg (fun arrow => arrow.thenMap Y.value) ev.arity_lower).trans
      (congrArg (rule.arity.change p.left).thenMap h.preserves.symm))
  projects := (congrArg (fun arrow => ev.arityPath.thenMap (applyPaths arrow)) Y.over).trans ev.arity_index

/-- The next constructor is an actual value on the old path model, with the
    complete previously specified guard. -/
def apex : Model rule where
  old := p.apex
  value := p.read (valueName h ev)
  over := p.read_index (valueName h ev)
  onBoundary := p.ext
    ((congrArg (inclusion (rule.arity.face p.apex)).thenMap (p.read_index (valueName h ev))).trans
      (rule.boundary_over p.apex).symm)
    ((congrArg (inclusion (rule.arity.face p.apex)).thenMap (p.read_left (valueName h ev))).trans
      (lower_guard (X := X) p))
    ((congrArg (inclusion (rule.arity.face p.apex)).thenMap (p.read_line (valueName h ev))).trans
      (whole_guard (Y := Y) (X := X) ev))

theorem apex_reads :
    (apex h ev).value.thenMap p.totalLine = ev.arityPath.thenMap (applyPaths Y.value) :=
  p.read_line (valueName h ev)

def left : Arrow (apex h ev) X := ⟨p.left, p.read_left (valueName h ev)⟩

def right : Arrow (apex h ev) Y :=
  ⟨p.right, (p.read_right (valueName h ev)).trans
    ((congrArg ev.arityPath.thenMap (pathEndpoint Y.value true)).trans
      (congrArg (fun arrow => arrow.thenMap Y.value) ev.arity_upper))⟩

private theorem graph_preserves :
    X.value.thenMap (carrier.map p.graph).total.value =
      (rule.arity.change p.graph).thenMap (apex h ev).value := by
  apply p.ext
  · calc
      _ = (X.value.thenMap (carrier.obj X.old).projection.value).thenMap (carrier.map p.graph).index.value :=
        Map.equal_of_apply_eq fun point => ((carrier.map p.graph).commutes_at (X.value.apply point)).symm
      _ = (rule.index X.old).thenMap (carrier.map p.graph).index.value :=
        congrArg (fun arrow => arrow.thenMap (carrier.map p.graph).index.value) X.over
      _ = (rule.arity.change p.graph).thenMap (rule.index p.apex) := rule.index_natural p.graph
      _ = _ := congrArg (rule.arity.change p.graph).thenMap (apex h ev).over.symm
  · have base : (carrier.map p.graph).thenMap (carrier.map p.left) =
        SignatureNativeDependentSorts.Arrow.id (carrier.obj X.old) :=
      (carrier.map_comp p.graph p.left).symm.trans
        ((congrArg (fun arrow : C.Hom X.old X.old => carrier.map arrow) p.graph_left).trans (carrier.map_id X.old))
    have arity : (rule.arity.change p.graph).thenMap (rule.arity.change p.left) =
        Map.identityMap (rule.arity.space X.old) :=
      (rule.arity.change_comp p.graph p.left).symm.trans
        ((congrArg (fun arrow : C.Hom X.old X.old => rule.arity.change arrow) p.graph_left).trans
          (rule.arity.change_id X.old))
    calc
      _ = X.value := Map.equal_of_apply_eq fun point =>
        congrArg (fun arrow => arrow.total.value.apply (X.value.apply point)) base
      _ = (rule.arity.change p.graph).thenMap (low (X := X) p) :=
        (congrArg (fun arrow => arrow.thenMap X.value) arity).symm
      _ = _ := congrArg (rule.arity.change p.graph).thenMap (p.read_left (valueName h ev)).symm
  · calc
      _ = (X.value.thenMap (carrier.map h.old).total.value).thenMap (constant _) :=
        congrArg X.value.thenMap p.total_graph
      _ = ((rule.arity.change h.old).thenMap Y.value).thenMap (constant _) :=
        congrArg (fun arrow => arrow.thenMap (constant _)) h.preserves
      _ = ((rule.arity.change h.old).thenMap (constant (rule.arity.space Y.old))).thenMap (applyPaths Y.value) :=
        (congrArg (rule.arity.change h.old).thenMap (pathConstant Y.value)).symm
      _ = _ := (congrArg (fun arrow => arrow.thenMap (applyPaths Y.value)) ev.arity_graph).symm.trans
        (congrArg (rule.arity.change p.graph).thenMap (apex_reads h ev).symm)

def graph : Arrow X (apex h ev) := ⟨p.graph, graph_preserves h ev⟩

/-- Adjoining a guarded constructor keeps the entire old path diagram
    strictly underneath the new one. -/
def extend : Diagram (extendedCarrier rule) h where
  apex := apex h ev
  left := left h ev
  right := right h ev
  graph := graph h ev
  graph_left := Arrow.ext p.graph_left
  graph_right := Arrow.ext p.graph_right
  marked := p.marked
  jointKan := p.jointKan
  indexLine := p.indexLine
  totalLine := p.totalLine
  index_lower := p.index_lower
  index_upper := p.index_upper
  index_graph := p.index_graph
  total_lower := p.total_lower
  total_upper := p.total_upper
  total_graph := p.total_graph
  projects := p.projects
  read := p.read
  read_index := p.read_index
  read_left := p.read_left
  read_line := p.read_line
  ext := p.ext

end Construction

/-- This operation can be iterated along a finite signature in prefix order. -/
def extendPaths (rule : Rule carrier) (previous : Paths carrier)
    (evaluate : ∀ {X Y : C.Obj} (f : C.Hom X Y), Evaluation rule (previous f)) :
    Paths (extendedCarrier rule) := fun f => extend f (evaluate f.old)

end
end NatCubical.Glue.Sections.SignatureNativeGuardedPrefixPaths
