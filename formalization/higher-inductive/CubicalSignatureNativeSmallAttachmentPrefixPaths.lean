import CubicalSignatureNativeUniversePathNames
import CubicalSignatureNativeSmallAttachmentHypercovers
import CubicalSignatureNativePrefixUniversePathMarking

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentPrefixPaths

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixPaths (Paths)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow category forget)
open SignatureNativeUniversePathNames (Name name name_base name_source name_whole maps_ext)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths endpoint constant)
open RoofLocalization (Functor)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity)

/-- The whole literal attachment moves over the actual arity path.
    This compares the original selected seed and constructor, in every degree. -/
structure Motion where
  value : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    Map (attached.total (P.paths f).apex) (paths (attached.total Y))
  projects : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (value f).thenMap (applyPaths (attached.project Y)) = (attached.project (P.paths f).apex).thenMap (arity.motion f)
  lower : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (value f).thenMap (endpoint (attached.total Y) false) =
      (attached.map (P.paths f).left).value.thenMap (attached.map f).value
  upper : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (value f).thenMap (endpoint (attached.total Y) true) = (attached.map (P.paths f).right).value
  graph : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (attached.map (P.paths f).graph).value.thenMap (value f) =
      (attached.map f).value.thenMap (constant (attached.total Y))

abbrev carrier := (forget attached).comp P.carrier

variable {attached} {X Y : Model attached} (f : Arrow X Y) (move : Motion attached)

private abbrev prior := P.paths f.old
private abbrev U := f.display

private theorem end_natural {A E : Context.{u}} (m : Map A E) (side : Bool) :
    (applyPaths m).thenMap (endpoint E side) = (endpoint A side).thenMap m :=
  Map.equal_of_apply_eq fun point => m.natural point (CubeSub.close side)

private theorem constant_natural {A E : Context.{u}} (m : Map A E) :
    (constant A).thenMap (applyPaths m) = m.thenMap (constant E) :=
  Map.equal_of_apply_eq fun point => (m.natural point CubeSub.weaken).symm

private theorem name_over (V : Model attached) : V.name.value.thenMap V.project = attached.project V.old :=
  Map.equal_of_apply_eq V.name.over

private theorem mapped_over {A E : P.models.Obj} (g : P.models.Hom A E) :
    (attached.map g).value.thenMap (attached.project E) = (attached.project A).thenMap (arity.change g) :=
  Map.equal_of_apply_eq (attached.map g).over

def request : Name f.display (attached.total (prior f).apex) where
  base := attached.project (prior f).apex
  source := (attached.map (prior f).left).value.thenMap X.name.value
  whole := (move.value f.old).thenMap (applyPaths Y.name.value)
  source_over := (congrArg (attached.map (prior f).left).value.thenMap (name_over X)).trans
    (mapped_over (prior f).left)
  whole_over := (congrArg (fun map => (move.value f.old).thenMap (applyPaths map)) (name_over Y)).trans (move.projects f.old)
  starts := (congrArg (move.value f.old).thenMap (end_natural Y.name.value false)).trans
    ((congrArg (fun map => map.thenMap Y.name.value) (move.lower f.old)).trans
      (congrArg (attached.map (prior f).left).value.thenMap f.reads.symm))

open SignatureNativePrefixUniversePaths (trajectory trajectory_upper trajectory_graph graph_left graph_right)

abbrev path := @SignatureNativePrefixUniversePaths.apex B P.models P.carrier P.paths arity X.display Y.display f.display

/-- Name the whole raw attachment inside the canonical small universe path model. -/
def apex : Model attached where
  display := path f
  name := ⟨name f.display (request f move),
    fun point => congrArg (fun map => map.apply point) (name_base f.display (request f move))⟩

private abbrev low := SignatureNativePrefixUniversePaths.left f.display
private abbrev high := SignatureNativePrefixUniversePaths.right f.display
private abbrev degenerate := SignatureNativePrefixUniversePaths.graph f.display

def left : Arrow (apex f move) X :=
  ⟨low f, name_source f.display (request f move)⟩

def right : Arrow (apex f move) Y where
  display := high f
  reads :=
    (congrArg (apex f move).name.value.thenMap (trajectory_upper f.display).symm).trans
      ((congrArg (fun map => map.thenMap (endpoint Y.total true)) (name_whole f.display (request f move))).trans
        ((congrArg (move.value f.old).thenMap (end_natural Y.name.value true)).trans
          (congrArg (fun map => map.thenMap Y.name.value) (move.upper f.old))))

private theorem graph_base :
    (X.name.value.thenMap (degenerate f).value.value).thenMap (path f).projection =
      ((attached.map (prior f).graph).value.thenMap (apex f move).name.value).thenMap (path f).projection :=
  (Map.equal_of_apply_eq fun point => (degenerate f).value.over (X.name.value.apply point)).trans
    ((congrArg (fun map => map.thenMap (arity.change (prior f).graph)) (name_over X)).trans
      ((mapped_over (prior f).graph).symm.trans
        (congrArg (attached.map (prior f).graph).value.thenMap (name_base f.display (request f move)).symm)))

private theorem graph_source :
    (X.name.value.thenMap (degenerate f).value.value).thenMap (low f).value.value =
      ((attached.map (prior f).graph).value.thenMap (apex f move).name.value).thenMap (low f).value.value := by
  have before := congrArg (fun arrow => X.name.value.thenMap arrow.value.value) (graph_left f.display)
  have sourceIdentity : (attached.map (prior f).graph).value.thenMap (attached.map (prior f).left).value =
      Map.identityMap (attached.total X.old) :=
    ((attached.map_comp (prior f).graph (prior f).left).symm.trans
      (congrArg (fun arrow => (attached.map arrow).value) (prior f).graph_left)).trans (attached.map_id X.old)
  exact before.trans ((congrArg (fun map => map.thenMap X.name.value) sourceIdentity).symm.trans
    (congrArg (attached.map (prior f).graph).value.thenMap (name_source f.display (request f move)).symm))

private theorem graph_whole :
    (X.name.value.thenMap (degenerate f).value.value).thenMap (trajectory f.display) =
      ((attached.map (prior f).graph).value.thenMap (apex f move).name.value).thenMap (trajectory f.display) :=
  (congrArg X.name.value.thenMap (trajectory_graph f.display)).trans
    ((congrArg (fun map => map.thenMap (constant Y.total)) f.reads).trans
      ((congrArg (attached.map f.old).value.thenMap (constant_natural Y.name.value)).symm.trans
        ((congrArg (fun map => map.thenMap (applyPaths Y.name.value)) (move.graph f.old)).symm.trans
          (congrArg (attached.map (prior f).graph).value.thenMap (name_whole f.display (request f move)).symm))))

def graph : Arrow X (apex f move) :=
  ⟨degenerate f, maps_ext f.display (graph_base f move) (graph_source f move) (graph_whole f move)⟩

private theorem graph_left_actual : (graph f move).thenDo (left f move) = Arrow.id X :=
  Arrow.ext (prior f).graph_left (congrArg (fun arrow => arrow.value.value) (graph_left f.display))

private theorem graph_right_actual : (graph f move).thenDo (right f move) = f :=
  Arrow.ext (prior f).graph_right (congrArg (fun arrow => arrow.value.value) (graph_right f.display))

/-- The ambient native path factorization restricts to the actual strict
    attachment models, with its original mark and both strict readbacks. -/
def pathsOver (attached : Attachment arity) (move : Motion attached) : Paths (carrier attached) := fun f => {
  apex := apex f move
  left := left f move
  right := right f move
  graph := graph f move
  graph_left := graph_left_actual f move
  graph_right := graph_right_actual f move
  marked := (prior f).marked
  jointKan := (prior f).jointKan
  indexLine := (prior f).indexLine
  totalLine := (prior f).totalLine
  index_lower := (prior f).index_lower
  index_upper := (prior f).index_upper
  index_graph := (prior f).index_graph
  total_lower := (prior f).total_lower
  total_upper := (prior f).total_upper
  total_graph := (prior f).total_graph
  projects := (prior f).projects
  read := (prior f).read
  read_index := (prior f).read_index
  read_left := (prior f).read_left
  read_line := (prior f).read_line
  ext := (prior f).ext
}

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentPrefixPaths
