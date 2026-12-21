import CubicalSignatureNativeMixedPrefixes
import CubicalSignatureMarkedComma
import CubicalSignatureGuardedDerivedInitiality

namespace NatCubical.Glue.Sections.SignatureNativePrefixUnderSeed

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix Cone)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixMatchingLimits (Terminal)
open SignatureNativePrefixExpressions (Shape)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open GuardedDerivedInitiality (Initial)
open OperationalHypercovers (Pullback)
open GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} (P : Prefix B) (seed : P.models.Obj)

private abbrev identity := RoofNerves.Nerve.identity P.models

abbrev Object := MarkedComma.Object (identity P) seed
abbrev Category := MarkedComma.category (identity P) seed

def forget : Functor (Category P seed) P.models where
  obj X := X.model
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev carrier := (forget P seed).comp P.carrier

private def paths : Paths (carrier P seed) := fun {X Y} f => by
  let old := P.paths f.val
  let apex : Object P seed := ⟨old.apex, P.models.thenDo X.route old.graph⟩
  have left : P.models.thenDo apex.route old.left = X.route :=
    (P.models.assoc _ _ _).trans
      ((congrArg (P.models.thenDo X.route) old.graph_left).trans (P.models.then_id _))
  have right : P.models.thenDo apex.route old.right = Y.route :=
    (P.models.assoc _ _ _).trans ((congrArg (P.models.thenDo X.route) old.graph_right).trans f.property)
  exact {
    apex := apex
    left := ⟨old.left, left⟩
    right := ⟨old.right, right⟩
    graph := ⟨old.graph, rfl⟩
    graph_left := Subtype.ext old.graph_left
    graph_right := Subtype.ext old.graph_right
    marked := old.marked
    jointKan := old.jointKan
    indexLine := old.indexLine
    totalLine := old.totalLine
    index_lower := old.index_lower
    index_upper := old.index_upper
    index_graph := old.index_graph
    total_lower := old.total_lower
    total_upper := old.total_upper
    total_graph := old.total_graph
    projects := old.projects
    read := old.read
    read_index := old.read_index
    read_left := old.read_left
    read_line := old.read_line
    ext := fun a b c => old.ext a b c }

private def terminal : Terminal (carrier P seed) where
  obj := ⟨P.terminal.obj, P.terminal.arrow seed⟩
  arrow X := ⟨P.terminal.arrow X.model, P.terminal.unique _⟩
  unique f := Subtype.ext (P.terminal.unique f.val)
  fibration X := P.terminal.fibration X.model
  sectionMap := P.terminal.sectionMap
  section_over := P.terminal.section_over
  retract := P.terminal.retract

private def liftCone {X Y Z : Object P seed} (a : (Category P seed).Hom X Z)
    (b : (Category P seed).Hom Y Z) (old : Cone P.carrier a.val b.val) :
    Cone (carrier P seed) a b := by
  let pb := old.cone
  have together : P.models.thenDo X.route a.val = P.models.thenDo Y.route b.val :=
    a.property.trans b.property.symm
  let apex : Object P seed := ⟨pb.apex, pb.lift X.route Y.route together⟩
  let left : (Category P seed).Hom apex X := ⟨pb.left, pb.lift_left _ _ _⟩
  let right : (Category P seed).Hom apex Y := ⟨pb.right, pb.lift_right _ _ _⟩
  let lift {Q : Object P seed} (f : (Category P seed).Hom Q X)
      (g : (Category P seed).Hom Q Y)
      (same : (Category P seed).thenDo f a = (Category P seed).thenDo g b) :
      (Category P seed).Hom Q apex := by
    let move := pb.lift f.val g.val (congrArg Subtype.val same)
    refine ⟨move, pb.unique X.route Y.route together _ ?_ ?_⟩
    · exact (P.models.assoc _ _ _).trans
        ((congrArg (P.models.thenDo Q.route) (pb.lift_left _ _ _)).trans f.property)
    · exact (P.models.assoc _ _ _).trans
        ((congrArg (P.models.thenDo Q.route) (pb.lift_right _ _ _)).trans g.property)
  refine ⟨⟨apex, left, right, Subtype.ext pb.square, lift, ?_, ?_, ?_⟩, old.atIndex, old.atTotal⟩
  · intro Q f g same
    exact Subtype.ext (pb.lift_left f.val g.val (congrArg Subtype.val same))
  · intro Q f g same
    exact Subtype.ext (pb.lift_right f.val g.val (congrArg Subtype.val same))
  · intro Q f g same move onLeft onRight
    exact Subtype.ext (pb.unique f.val g.val (congrArg Subtype.val same) move.val
      (congrArg Subtype.val onLeft) (congrArg Subtype.val onRight))

/-- Adjoining a specified earlier route preserves the actual model carrier,
    matching paths, fibrations, marked arrows and chosen pullback squares. -/
def under : Prefix B where
  models := Category P seed
  carrier := carrier P seed
  paths := paths P seed
  Fibration f := P.Fibration f.val
  Marked f := P.Marked f.val
  coreMarked proof := P.coreMarked proof
  coreFib chosen := P.coreFib chosen
  identityMarked X := P.identityMarked X.model
  composeFib first next := P.composeFib first next
  composeMarked first next := P.composeMarked first next
  isoMarked inverse := P.isoMarked ⟨inverse.inv.val,
    congrArg Subtype.val inverse.forward_inv, congrArg Subtype.val inverse.inv_forward⟩
  markedFib proof := P.markedFib proof
  terminal := terminal P seed
  terminalFib X := P.terminalFib X.model
  pullback a b fib :=
    let old := P.pullback a.val b.val fib
    ⟨liftCone P seed a b old.1, old.2⟩
  markedPullback a b proof :=
    let old := P.markedPullback a.val b.val proof
    ⟨liftCone P seed a b old.val, old.property⟩
  rightFib f := P.rightFib f.val
  leftMarked f := P.leftMarked f.val

def origin : Object P seed := ⟨seed, P.models.id seed⟩

/-- The named seed is strict initial in its own category of routes. -/
def initial : Initial (D := (under P seed).models) (origin P seed) where
  arrow X := ⟨X.route, P.models.id_then _⟩
  unique _ f := Subtype.ext ((P.models.id_then f.val).symm.trans f.property)

/-- The arity retains its literal coordinates and the whole original motion. -/
def shape (arity : Shape P.paths) : Shape (under P seed).paths where
  space X := arity.space X.model
  change f := arity.change f.val
  change_id X := arity.change_id X.model
  change_comp f g := arity.change_comp f.val g.val
  motion f := arity.motion f.val
  motion_lower f := arity.motion_lower f.val
  motion_upper f := arity.motion_upper f.val
  motion_graph f := arity.motion_graph f.val

end
end NatCubical.Glue.Sections.SignatureNativePrefixUnderSeed
