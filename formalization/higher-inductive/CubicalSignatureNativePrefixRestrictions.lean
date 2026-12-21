import CubicalSignatureNativeMixedTelescope

namespace NatCubical.Glue.Sections.SignatureNativePrefixRestrictions

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism indices totals)
open SignatureNativeMixedTelescope (Telescope)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (endpoint constant applyPaths)

universe u

noncomputable section

variable {B : Context.{u}}

/-- Forget later declarations while retaining the whole earlier model
    path. The comparison is made at the path apex, both legs and graph. -/
structure Restriction (old next : Prefix B) where
  functor : Functor next.models old.models
  apex : ∀ {X Y : next.models.Obj} (f : next.models.Hom X Y),
    old.models.Hom (functor.obj (next.paths f).apex) (old.paths (functor.map f)).apex
  left : ∀ {X Y : next.models.Obj} (f : next.models.Hom X Y),
    old.models.thenDo (apex f) (old.paths (functor.map f)).left = functor.map (next.paths f).left
  right : ∀ {X Y : next.models.Obj} (f : next.models.Hom X Y),
    old.models.thenDo (apex f) (old.paths (functor.map f)).right = functor.map (next.paths f).right
  graph : ∀ {X Y : next.models.Obj} (f : next.models.Hom X Y),
    old.models.thenDo (functor.map (next.paths f).graph) (apex f) = (old.paths (functor.map f)).graph

namespace Restriction

variable {old middle next : Prefix B}

def identity (P : Prefix B) : Restriction P P where
  functor := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩
  apex f := P.models.id (P.paths f).apex
  left f := P.models.id_then (P.paths f).left
  right f := P.models.id_then (P.paths f).right
  graph f := P.models.then_id (P.paths f).graph

def thenDo (first : Restriction old middle) (later : Restriction middle next) : Restriction old next where
  functor := later.functor.comp first.functor
  apex f := old.models.thenDo (first.functor.map (later.apex f)) (first.apex (later.functor.map f))
  left f := (old.models.assoc _ _ _).trans
    ((congrArg (old.models.thenDo (first.functor.map (later.apex f))) (first.left (later.functor.map f))).trans
      ((first.functor.map_comp _ _).symm.trans (congrArg first.functor.map (later.left f))))
  right f := (old.models.assoc _ _ _).trans
    ((congrArg (old.models.thenDo (first.functor.map (later.apex f))) (first.right (later.functor.map f))).trans
      ((first.functor.map_comp _ _).symm.trans (congrArg first.functor.map (later.right f))))
  graph f := (old.models.assoc _ _ _).symm.trans
    ((congrArg (fun head => old.models.thenDo head (first.apex (later.functor.map f)))
      ((first.functor.map_comp _ _).symm.trans (congrArg first.functor.map (later.graph f)))).trans
        (first.graph (later.functor.map f)))

variable (restriction : Restriction old next)

/-- The old evaluated arity reads the selected ancestor of each new
    model and the entire old trajectory of each new model arrow. -/
def shape (S : Shape old.paths) : Shape next.paths where
  space X := S.space (restriction.functor.obj X)
  change f := S.change (restriction.functor.map f)
  change_id X := (congrArg S.change (restriction.functor.map_id X)).trans (S.change_id _)
  change_comp f g := (congrArg S.change (restriction.functor.map_comp f g)).trans (S.change_comp _ _)
  motion f := (S.change (restriction.apex f)).thenMap (S.motion (restriction.functor.map f))
  motion_lower f := (congrArg (S.change (restriction.apex f)).thenMap (S.motion_lower (restriction.functor.map f))).trans
    (congrArg (fun map => map.thenMap (S.change (restriction.functor.map f)))
      ((S.change_comp (restriction.apex f) _).symm.trans (congrArg S.change (restriction.left f))))
  motion_upper f := (congrArg (S.change (restriction.apex f)).thenMap (S.motion_upper (restriction.functor.map f))).trans
    ((S.change_comp (restriction.apex f) _).symm.trans (congrArg S.change (restriction.right f)))
  motion_graph f := (congrArg (fun map => map.thenMap (S.motion (restriction.functor.map f)))
    ((S.change_comp _ (restriction.apex f)).symm.trans (congrArg S.change (restriction.graph f)))).trans
      (S.motion_graph (restriction.functor.map f))

def morphism {S T : Shape old.paths} (term : Morphism S T) : Morphism (restriction.shape S) (restriction.shape T) where
  map X := term.map (restriction.functor.obj X)
  natural f := term.natural (restriction.functor.map f)
  preserves f :=
    (congrArg (fun map => map.thenMap (T.motion (restriction.functor.map f))) (term.natural (restriction.apex f))).trans
      (congrArg (S.change (restriction.apex f)).thenMap (term.preserves (restriction.functor.map f)))

theorem morphism_comp {S T U : Shape old.paths} (first : Morphism S T) (later : Morphism T U) :
    restriction.morphism (first.thenMap later) = (restriction.morphism first).thenMap (restriction.morphism later) :=
  Morphism.ext rfl

private theorem shape_ext {P : Prefix B} {first next : Shape P.paths}
    (space : first.space = next.space) (change : HEq (@first.change) (@next.change))
    (motion : HEq (@first.motion) (@next.motion)) : first = next := by
  cases first
  cases next
  cases space
  cases change
  cases motion
  rfl

theorem shape_identity (S : Shape old.paths) : (identity old).shape S = S := by
  refine shape_ext ?_ ?_ ?_
  · rfl
  · rfl
  apply heq_of_eq
  funext X Y f
  exact congrArg (fun map => map.thenMap (S.motion f)) (S.change_id (old.paths f).apex)

theorem shape_comp (first : Restriction old middle) (later : Restriction middle next) (S : Shape old.paths) :
    (first.thenDo later).shape S = later.shape (first.shape S) := by
  refine shape_ext ?_ ?_ ?_
  · rfl
  · rfl
  apply heq_of_eq
  funext X Y f
  exact congrArg (fun map => map.thenMap (S.motion (first.functor.map (later.functor.map f))))
    (S.change_comp (first.functor.map (later.apex f)) (first.apex (later.functor.map f)))

/-- Successive and composite restrictions have the same evaluated
    inputs. Their literal identity compares the complete motions. -/
def composeShape (first : Restriction old middle) (later : Restriction middle next) (S : Shape old.paths) :
    Morphism (later.shape (first.shape S)) ((first.thenDo later).shape S) where
  map _ := Map.identityMap _
  natural _ := rfl
  preserves f := congrArg (fun map => map.thenMap (S.motion (first.functor.map (later.functor.map f))))
    (S.change_comp (first.functor.map (later.apex f)) (first.apex (later.functor.map f)))

/-- Ancestry restrictions also retain both original native sorts as
    literally the same evaluated shape in the enlarged model category. -/
structure Coordinates : Prop where
  index : restriction.shape (indices old.paths) = indices next.paths
  total : restriction.shape (totals old.paths) = totals next.paths

namespace Coordinates

theorem identity (P : Prefix B) : Coordinates (Restriction.identity P) :=
  ⟨shape_identity (indices P.paths), shape_identity (totals P.paths)⟩

theorem thenDo {first : Restriction old middle} {later : Restriction middle next}
    (left : Coordinates first) (right : Coordinates later) : Coordinates (first.thenDo later) :=
  ⟨(shape_comp first later _).trans ((congrArg later.shape left.index).trans right.index),
    (shape_comp first later _).trans ((congrArg later.shape left.total).trans right.total)⟩

end Coordinates

end Restriction

section Extensions

open SignatureNativeMixedTelescope (Guarded)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule TerminalFibres)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineLimits (PathReady)
open SignatureNativeMixedCodeLineExtension (Cones Ready literalCones withCones)
open SignatureNativePointedRoofs (unitFamily)

variable {old : Prefix B}

def guarded (declaration : Guarded old) : Restriction old declaration.next where
  functor := SignatureNativeGuardedCellModels.forget declaration.rule
  apex f := old.models.id (old.paths f.old).apex
  left f := old.models.id_then (old.paths f.old).left
  right f := old.models.id_then (old.paths f.old).right
  graph f := old.models.then_id (old.paths f.old).graph

def sort (S : Shape old.paths) : Restriction old (old.adjoinUniverse S) where
  functor := SignatureNativePrefixUniverseModels.forget S
  apex f := old.models.id (old.paths f.old).apex
  left f := old.models.id_then (old.paths f.old).left
  right f := old.models.id_then (old.paths f.old).right
  graph f := old.models.then_id (old.paths f.old).graph

def endpointGuard {S : Shape old.paths} {entry : Endpoint S} {motion : Motions entry}
    (rule : Rule entry motion) (names : Naming entry motion) (fibres : TerminalFibres rule old.terminal.obj)
    (base : old.Supported S) (support : EndpointSupport old entry) :
    Restriction old (SignatureNativePrefixGuardedEndpoints.adjoin rule names fibres base support) where
  functor := SignatureNativePrefixGuardedEndpoints.forget rule
  apex f := old.models.id (old.paths f.old).apex
  left f := old.models.id_then (old.paths f.old).left
  right f := old.models.id_then (old.paths f.old).right
  graph f := old.models.then_id (old.paths f.old).graph

def codeLine {S : Shape old.paths} (ends : Bool → Endpoint S)
    (unitEnds : ∀ side, (ends side).family old.terminal.obj = unitFamily (S.space old.terminal.obj))
    (selected : ∀ {X Y : Model ends} (f : Arrow X Y), PathReady f) (cones : Cones old ends) :
    Restriction old (withCones old ends unitEnds selected cones) where
  functor := SignatureNativePrefixCodeLineModels.forget ends
  apex f := old.models.id (old.paths f.native.old).apex
  left f := old.models.id_then (old.paths f.native.old).left
  right f := old.models.id_then (old.paths f.native.old).right
  graph f := old.models.then_id (old.paths f.native.old).graph

/-- Restriction from a signed code line selected by whole-path naming. -/
def namedCodeLine {S : Shape old.paths} (ends : Bool → Endpoint S)
    (terminal : SignatureNativeMixedCodeLineNamedExtension.TerminalChoice old ends)
    (motion : ∀ side, SignatureNativePrefixEndpointTotals.Motions (ends side))
    (named : ∀ side, SignatureNativePrefixEndpointPathNames.Naming (ends side) (motion side))
    (cones : Cones old ends) : Restriction old
      (SignatureNativeMixedCodeLineNamedExtension.withNamed old ends terminal motion named cones) where
  functor := SignatureNativePrefixCodeLineModels.forget ends
  apex f := old.models.id (old.paths f.native.old).apex
  left f := old.models.id_then (old.paths f.native.old).left
  right f := old.models.id_then (old.paths f.native.old).right
  graph f := old.models.then_id (old.paths f.native.old).graph

/-- Follow exactly the earlier-model projection at every constructor
    of the native mixed telescope, including both code-line forms. -/
def ofTelescope : ∀ {old next : Prefix B}, Telescope old next → Restriction old next
  | _, _, .endAt P => .identity P
  | _, _, .guarded declaration rest => (guarded declaration).thenDo (ofTelescope rest)
  | _, _, .sort S _ rest => (sort S).thenDo (ofTelescope rest)
  | _, _, .endpointGuard rule names fibres base support rest =>
    (endpointGuard rule names fibres base support).thenDo (ofTelescope rest)
  | _, _, .codeLine ends checked rest =>
    (codeLine ends checked.unitEnds checked.path (literalCones _ ends checked)).thenDo (ofTelescope rest)
  | _, _, .repairedCodeLine ends unitEnds selected cones rest =>
    (codeLine ends unitEnds selected cones).thenDo (ofTelescope rest)
  | _, _, .namedCodeLine ends terminal motion named cones rest =>
    (namedCodeLine ends terminal motion named cones).thenDo (ofTelescope rest)

theorem identity_motion {S : Shape old.paths} {X Y : old.models.Obj} (f : old.models.Hom X Y) :
    (S.change (old.models.id (old.paths f).apex)).thenMap (S.motion f) = S.motion f :=
  congrArg (fun change => change.thenMap (S.motion f)) (S.change_id (old.paths f).apex)

theorem guarded_coordinates (declaration : Guarded old) : (guarded declaration).Coordinates where
  index := by
    refine Restriction.shape_ext ?_ ?_ ?_
    · rfl
    · rfl
    apply heq_of_eq
    funext X Y f
    exact identity_motion (S := indices old.paths) f.old
  total := by
    refine Restriction.shape_ext ?_ ?_ ?_
    · rfl
    · rfl
    apply heq_of_eq
    funext X Y f
    exact identity_motion (S := totals old.paths) f.old

theorem sort_coordinates (S : Shape old.paths) : (sort S).Coordinates where
  index := by
    refine Restriction.shape_ext ?_ ?_ ?_
    · rfl
    · rfl
    apply heq_of_eq
    funext X Y f
    exact identity_motion (S := indices old.paths) f.old
  total := by
    refine Restriction.shape_ext ?_ ?_ ?_
    · rfl
    · rfl
    apply heq_of_eq
    funext X Y f
    exact identity_motion (S := totals old.paths) f.old

theorem endpointGuard_coordinates {S : Shape old.paths} {entry : Endpoint S} {motion : Motions entry}
    (rule : Rule entry motion) (names : Naming entry motion) (fibres : TerminalFibres rule old.terminal.obj)
    (base : old.Supported S) (support : EndpointSupport old entry) : (endpointGuard rule names fibres base support).Coordinates where
  index := by
    refine Restriction.shape_ext ?_ ?_ ?_
    · rfl
    · rfl
    apply heq_of_eq
    funext X Y f
    exact identity_motion (S := indices old.paths) f.old
  total := by
    refine Restriction.shape_ext ?_ ?_ ?_
    · rfl
    · rfl
    apply heq_of_eq
    funext X Y f
    exact identity_motion (S := totals old.paths) f.old

theorem codeLine_coordinates {S : Shape old.paths} (ends : Bool → Endpoint S)
    (unitEnds : ∀ side, (ends side).family old.terminal.obj = unitFamily (S.space old.terminal.obj))
    (selected : ∀ {X Y : Model ends} (f : Arrow X Y), PathReady f) (cones : Cones old ends) :
    (codeLine ends unitEnds selected cones).Coordinates where
  index := by
    refine Restriction.shape_ext ?_ ?_ ?_
    · rfl
    · rfl
    apply heq_of_eq
    funext X Y f
    exact identity_motion (S := indices old.paths) f.native.old
  total := by
    refine Restriction.shape_ext ?_ ?_ ?_
    · rfl
    · rfl
    apply heq_of_eq
    funext X Y f
    exact identity_motion (S := totals old.paths) f.native.old

theorem namedCodeLine_coordinates {S : Shape old.paths} (ends : Bool → Endpoint S)
    (terminal : SignatureNativeMixedCodeLineNamedExtension.TerminalChoice old ends)
    (motion : ∀ side, SignatureNativePrefixEndpointTotals.Motions (ends side))
    (named : ∀ side, SignatureNativePrefixEndpointPathNames.Naming (ends side) (motion side))
    (cones : Cones old ends) : (namedCodeLine ends terminal motion named cones).Coordinates where
  index := by
    refine Restriction.shape_ext ?_ ?_ ?_
    · rfl
    · rfl
    apply heq_of_eq
    funext X Y f
    exact identity_motion (S := indices old.paths) f.native.old
  total := by
    refine Restriction.shape_ext ?_ ?_ ?_
    · rfl
    · rfl
    apply heq_of_eq
    funext X Y f
    exact identity_motion (S := totals old.paths) f.native.old

theorem ofTelescope_coordinates {old next : Prefix B} (tape : Telescope old next) : (ofTelescope tape).Coordinates := by
  induction tape with
  | endAt P => exact .identity P
  | guarded declaration _ tail => exact (guarded_coordinates declaration).thenDo tail
  | sort S _ _ tail => exact (sort_coordinates S).thenDo tail
  | endpointGuard rule names fibres base support _ tail =>
      exact (endpointGuard_coordinates rule names fibres base support).thenDo tail
  | codeLine ends checked _ tail =>
      exact (codeLine_coordinates ends checked.unitEnds checked.path (literalCones _ ends checked)).thenDo tail
  | repairedCodeLine ends unitEnds selected cones _ tail =>
      exact (codeLine_coordinates ends unitEnds selected cones).thenDo tail
  | namedCodeLine ends terminal motion named cones _ tail =>
      exact (namedCodeLine_coordinates ends terminal motion named cones).thenDo tail

end Extensions

end
end NatCubical.Glue.Sections.SignatureNativePrefixRestrictions
