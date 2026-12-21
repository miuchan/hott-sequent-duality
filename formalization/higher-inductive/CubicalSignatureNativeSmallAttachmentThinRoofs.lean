import CubicalSignatureNativeSmallAttachmentCandidateBaseChange
import CubicalSignatureNativeSmallAttachmentHypercovers
import CubicalSignatureNativePrefixMemberIdentityTerminal
import CubicalSignatureCocycleNerveInitiality
import CubicalSignatureNativePrefixExternalPiTerminal

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentThinRoofs

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentCandidateBaseChange (pulled project project_marked)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)
open GuardedDerivedInitiality (Initial)
open SignatureCocycleNerveInitiality (Contraction constant)
open SignatureMarkedRoofTargetChange (post pull sourceHomotopy)
open BrownDenominators (ContractedFibres UniformFillers)
open RoofNerves

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity)

section Cartesian

variable {X Y : Model attached} {middle : P.models.Obj} (base : P.models.Hom middle Y.old)
  (arrow : Arrow X Y) (factor : P.models.Hom X.old middle) (agrees : P.models.thenDo factor base = arrow.old)

private abbrev lifted := SignatureNativePrefixUniverseModels.lift base arrow.display factor agrees

/-- The actual Cartesian displayed lift also preserves the whole name
    of the original attachment. -/
def liftProject : Arrow X (pulled attached Y base).model where
  display := lifted attached base arrow factor agrees
  reads := by
    apply Map.equal_of_apply_eq
    intro d point
    let named := (attached.map factor).value.apply point
    let lift := lifted attached base arrow factor agrees
    let projection := project attached Y base
    let comparison := SignatureNativePrefixUniverseModels.lift_projection base arrow.display factor agrees
    apply (Y.family.family.reindexLift (arity.change base)).ext
    · exact ((lift.value.over (X.name.value.apply point)).trans
        (congrArg (arity.change factor).apply (X.name.over point))).trans
        ((((pulled attached Y base).name.over named).trans ((attached.map factor).over point))).symm
    · have readLeft := (congrArg (fun move => move.value.value.apply (X.name.value.apply point)) comparison).trans
        (congrArg (fun map => map.apply point) arrow.reads)
      have readRight := (congrArg (fun map => map.apply named) projection.reads).trans
        ((congrArg (fun map => Y.name.value.apply (map.apply point)) (attached.map_comp factor base)).symm.trans
          (congrArg (fun route => Y.name.value.apply ((attached.map route).value.apply point)) agrees))
      exact readLeft.trans readRight.symm

theorem liftProject_reads : (liftProject attached base arrow factor agrees).thenDo (project attached Y base) = arrow :=
  Arrow.ext agrees (congrArg (fun move => move.value.value)
    (SignatureNativePrefixUniverseModels.lift_projection base arrow.display factor agrees))

theorem liftProject_unique (other : Arrow X (pulled attached Y base).model) (old : other.old = factor)
    (reads : other.thenDo (project attached Y base) = arrow) : other = liftProject attached base arrow factor agrees := by
  apply Arrow.ext old
  exact congrArg (fun move => move.value.value)
    (SignatureNativePrefixUniverseModels.lift_unique base arrow.display factor agrees other.display old (congrArg Arrow.display reads))

theorem project_ext {one next : Arrow X (pulled attached Y base).model} (old : one.old = next.old)
    (reads : one.thenDo (project attached Y base) = next.thenDo (project attached Y base)) : one = next := by
  let name := next.thenDo (project attached Y base)
  exact (liftProject_unique attached base name next.old rfl one old reads).trans
    (liftProject_unique attached base name next.old rfl next rfl rfl).symm

end Cartesian

variable (source target : Model attached)
  (earlier : Initial (D := P.models) source.old)
  (singleton : SingletonAlong target.project (Map.identityMap _))

private def intoTarget (first : Model attached) (old : P.models.Hom first.old target.old) : Arrow first target where
  display := ⟨old, ⟨(first.project.thenMap (arity.change old)).thenMap singleton.sectionMap,
    fun point => (singleton.chosen ((arity.change old).apply (first.project.apply point))).property⟩⟩
  reads := Map.equal_of_apply_eq fun point =>
    singleton.thin ((arity.change old).apply ((attached.project first.old).apply point))
      ((singleton.chosen ((arity.change old).apply (first.project.apply (first.name.value.apply point)))).property.trans
        (congrArg (arity.change old).apply (first.name.over point)))
      ((target.name.over ((attached.map old).value.apply point)).trans ((attached.map old).over point))

include singleton in
private theorem intoTarget_ext {first : Model attached} {one next : Arrow first target} (same : one.old = next.old) : one = next :=
  Arrow.ext same (Map.equal_of_apply_eq fun point =>
    singleton.thin ((arity.change one.old).apply (first.project.apply point)) (one.display.value.over point)
      ((next.display.value.over point).trans (congrArg (fun old => (arity.change old).apply (first.project.apply point)) same.symm)))

abbrev Roof := Cocycle (D := category attached) (Marked attached) source target
abbrev Roofs := Cocycle.category (D := category attached) (Marked attached) source target

private abbrev Refines (before after : Roof attached source target) :=
  Cocycle.Refinement (D := category attached) (Marked attached) before after

private abbrev replacement (roof : Roof attached source target) := (pulled attached source roof.left.old).model
private abbrev projection (roof : Roof attached source target) := project attached source roof.left.old

private def replaced (roof : Roof attached source target) : Roof attached source target :=
  ⟨replacement attached source target roof, projection attached source target roof,
    intoTarget attached target singleton _ roof.right.old, project_marked attached source roof.left.old roof.cover.1⟩

private def replacedMap {first next : Roof attached source target} (move : Refines attached source target first next) :
    Refines attached source target (replaced attached source target singleton first) (replaced attached source target singleton next) := by
  let agrees := congrArg Arrow.old move.left
  let comparing := liftProject attached next.left.old (projection attached source target first) move.value.old agrees
  refine ⟨comparing, liftProject_reads attached next.left.old (projection attached source target first) move.value.old agrees, ?_⟩
  have rightOld : P.models.thenDo move.value.old next.right.old = first.right.old :=
    congrArg (fun (named : Arrow first.apex target) => named.old) move.right
  exact intoTarget_ext attached target singleton rightOld

/-- Replace any real marked roof by its source display pulled along the
    original old left arrow. The target's singleton fibres force its right leg. -/
def normalize : Functor (Roofs attached source target) (Roofs attached source target) where
  obj := replaced attached source target singleton
  map := replacedMap attached source target singleton
  map_id roof := by
    apply Cocycle.Refinement.ext (D := category attached) (Marked attached)
    apply project_ext attached roof.left.old
    · rfl
    · exact (replacedMap attached source target singleton ((Roofs attached source target).id roof)).left.trans
        ((category attached).id_then _).symm
  map_comp {first middle last} one next := by
    apply Cocycle.Refinement.ext (D := category attached) (Marked attached)
    apply project_ext attached last.left.old
    · rfl
    · exact (replacedMap attached source target singleton ((Roofs attached source target).thenDo one next)).left.trans
        (((category attached).assoc _ _ _).trans
          ((congrArg ((category attached).thenDo (replacedMap attached source target singleton one).value)
            (replacedMap attached source target singleton next).left).trans (replacedMap attached source target singleton one).left)).symm

private def toReplacement (roof : Roof attached source target) :
    Refines attached source target roof (replaced attached source target singleton roof) :=
  let same := P.models.id_then roof.left.old
  let move := liftProject attached roof.left.old roof.left (P.models.id roof.apex.old) same
  ⟨move, liftProject_reads attached roof.left.old roof.left (P.models.id roof.apex.old) same,
    intoTarget_ext attached target singleton (P.models.id_then roof.right.old)⟩

def originalToReplacement : Transformation (Nerve.identity (Roofs attached source target))
    (normalize attached source target singleton) where
  component := toReplacement attached source target singleton
  natural {first next} move := by
    apply Cocycle.Refinement.ext (D := category attached) (Marked attached)
    apply project_ext attached next.left.old ((P.models.then_id _).trans (P.models.id_then _).symm)
    exact (((category attached).assoc _ _ _).trans
      ((congrArg ((category attached).thenDo move.value) (toReplacement attached source target singleton next).left).trans move.left)).trans
      (((category attached).assoc _ _ _).trans
        ((congrArg ((category attached).thenDo (toReplacement attached source target singleton first).value)
          (replacedMap attached source target singleton move).left).trans (toReplacement attached source target singleton first).left)).symm

def center : Roof attached source target :=
  ⟨source, Arrow.id source, intoTarget attached target singleton source (earlier.arrow target.old),
    (hypercovers attached).identities source⟩

private def fromCenter (roof : Roof attached source target) :
    Refines attached source target (center attached source target earlier singleton) (replaced attached source target singleton roof) :=
  let old := earlier.arrow roof.apex.old
  let agrees := (earlier.unique source.old (P.models.thenDo old roof.left.old)).trans (earlier.unique source.old (P.models.id source.old)).symm
  ⟨liftProject attached roof.left.old (Arrow.id source) old agrees,
    liftProject_reads attached roof.left.old (Arrow.id source) old agrees,
    intoTarget_ext attached target singleton (earlier.unique target.old (P.models.thenDo old roof.right.old))⟩

def centerToReplacement : Transformation
    (constant (Roofs attached source target) (Roofs attached source target) (center attached source target earlier singleton))
    (normalize attached source target singleton) where
  component := fromCenter attached source target earlier singleton
  natural {first next} move := by
    apply Cocycle.Refinement.ext (D := category attached) (Marked attached)
    apply project_ext attached next.left.old ((P.models.id_then _).trans (earlier.unique _ _).symm)
    exact (((category attached).assoc _ _ _).trans
      (((category attached).id_then _).trans (fromCenter attached source target earlier singleton next).left)).trans
        (((category attached).assoc _ _ _).trans
          ((congrArg ((category attached).thenDo (fromCenter attached source target earlier singleton first).value)
            (replacedMap attached source target singleton move).left).trans (fromCenter attached source target earlier singleton first).left)).symm

/-- The full marked roof category contracts into a singleton target.
    Arbitrary native roof apices, left covers, and refinements occur. -/
def contract : Contraction (Roofs attached source target) :=
  ⟨center attached source target earlier singleton,
    .trans (.step (Nerve.transformationHomotopy (originalToReplacement attached source target singleton)))
      (.reverse (.step (Nerve.transformationHomotopy (centerToReplacement attached source target earlier singleton))))⟩

section ContractedTarget

/-- The unit display over the target's own old model retains the literal
    original attachment and external parameter. -/
def unitTarget : Model attached where
  display := ⟨target.old, unitFamily (arity.space target.old)⟩
  name := ⟨⟨fun point => ⟨(attached.project target.old).apply point, PUnit.unit⟩,
    fun point sub => Sigma.ext ((attached.project target.old).natural point sub) HEq.rfl⟩, fun _ => rfl⟩

private def unitFibre : SingletonAlong (unitTarget attached target).project (Map.identityMap _) :=
  SignatureNativePrefixExternalPiTerminal.unit (unitTarget attached target).family rfl

def unitArrow : Arrow target (unitTarget attached target) :=
  intoTarget attached (unitTarget attached target) (unitFibre attached target) target (P.models.id target.old)

private abbrev unitMatching := matchingTarget (unitArrow attached target).display

private def matchingBase : Map (unitMatching attached target) (arity.space target.old) := ⟨fun point => point.val.2, fun _ _ => rfl⟩

private def fromBase : Map (arity.space target.old) (unitMatching attached target) :=
  ⟨fun point => ⟨(⟨(arity.change (P.models.id target.old)).apply point, PUnit.unit⟩, point), rfl⟩,
    fun point sub => Subtype.ext (Prod.ext
      (Sigma.ext ((arity.change (P.models.id target.old)).natural point sub) (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))) rfl)⟩

theorem unitMarked (uniform : UniformFillers (over := target.project) Cofibrations.original) : Marked attached (unitArrow attached target) := by
  refine ⟨P.identityMarked target.old, ⟨UniformFillers.retract (larger := target.project) ?_ uniform⟩⟩
  refine {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := matchingBase attached target
    backBase := fromBase attached target
    intoSquare := fun _ => rfl
    backSquare := ?_
    domainCancel := fun _ => rfl
    baseCancel := ?_ }
  · intro d point
    apply Subtype.ext
    apply Prod.ext
    · exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))
    · rfl
  · intro d point
    apply Subtype.ext
    exact Prod.ext (Sigma.ext point.property (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))) rfl

/-- A native target with a uniform relative projection admits the full
    roof contraction as well. Its unit comparison changes only the actual
    right endpoint, with the original marked pullback as inverse. -/
def contractUniform (uniform : UniformFillers (over := target.project) Cofibrations.original) :
    Contraction (Roofs attached source target) :=
  let arrow := unitArrow attached target
  let marked := unitMarked attached target uniform
  let marks : ∀ {X Y : (category attached).Obj}, (category attached).Hom X Y → Prop := Marked attached
  let covers := hypercovers attached
  (contract attached source (unitTarget attached target) earlier (unitFibre attached target)).retractAlong
    (post marks source arrow) (pull marks covers arrow marked source)
    (.reverse (.step (sourceHomotopy (C := category attached) marks covers arrow marked source)))

def contractFibres (contracted : ContractedFibres target.project) : Contraction (Roofs attached source target) :=
  contractUniform attached source target earlier
    (contracted.toUniformFillers target.family.kan)

end ContractedTarget

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentThinRoofs
