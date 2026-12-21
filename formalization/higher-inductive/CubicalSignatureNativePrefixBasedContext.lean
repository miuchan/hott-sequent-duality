import CubicalSignatureNativePrefixPathConnections
import CubicalSignatureNativePrefixFillerArities

namespace NatCubical.Glue.Sections.SignatureNativePrefixBasedContext

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism constantMorphism pathMorphism lift)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixPathConnections (connection connection_false connection_true pair)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S E I : Shape P} (over : Morphism E I) (index : Morphism S I) (start : Morphism S E)
  (typed : start.thenMap over = index)

private abbrev projected := index.thenMap (constantMorphism I)

include typed in
private theorem cap_over : start.thenMap over = (projected index).thenMap (endpointMorphism I false) :=
  typed.trans (Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    (restrict_weaken_close (I.space X) ((index.map X).apply point) false).symm))

private abbrev request := SignatureNativePrefixFillerArities.request over start (projected index) (cap_over over index start typed)

private abbrev lower := SignatureNativePrefixFillerArities.lower over

/-- A based argument keeps the original parameter and the whole path at
    its constant index, with the actual prescribed starting member. -/
abbrev based := SignatureNativePrefixFillerArities.fillers over start (projected index) (cap_over over index start typed)

abbrev argument := SignatureNativePrefixFillerArities.argument over start (projected index) (cap_over over index start typed)

abbrev whole := SignatureNativePrefixFillerArities.whole over start (projected index) (cap_over over index start typed)

abbrev reached := (whole over index start typed).thenMap (endpointMorphism E true)

theorem whole_lower : (whole over index start typed).thenMap (endpointMorphism E false) =
    (argument over index start typed).thenMap start :=
  SignatureNativePrefixFillerArities.whole_cap over start (projected index) (cap_over over index start typed)

theorem whole_index : (whole over index start typed).thenMap (pathMorphism over) =
    (argument over index start typed).thenMap (projected index) :=
  SignatureNativePrefixFillerArities.whole_base over start (projected index) (cap_over over index start typed)

theorem reached_index : (reached over index start typed).thenMap over =
    (argument over index start typed).thenMap index := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact ((over.map X).natural point.val.2 (CubeSub.close true)).symm.trans
    ((congrArg (fun value => (I.space X).restrict value (CubeSub.close true))
      (congrArg (fun value => value.val.2) point.property)).trans
        (restrict_weaken_close (I.space X) ((index.map X).apply point.val.1) true))

private abbrev constantStart := start.thenMap (constantMorphism E)

private theorem reflexive_fit (X : C.Obj) :
    (request over index start typed).map X = ((constantStart start).map X).thenMap ((lower over).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  apply Prod.ext
  · exact (restrict_weaken_close (E.space X) ((start.map X).apply point) false).symm
  · exact (congrArg (fun value => (I.space X).restrict value CubeSub.weaken)
      (congrArg (fun move => (move.map X).apply point) typed)).symm.trans
      ((over.map X).natural ((start.map X).apply point) CubeSub.weaken)

/-- The checked start gives the original parameter and its actual
    degenerate based proof. -/
def reflexivity : Morphism S (based over index start typed) :=
  lift (request over index start typed) (lower over) (Morphism.id S) (constantStart start)
    (reflexive_fit over index start typed)

theorem reflexivity_argument : (reflexivity over index start typed).thenMap (argument over index start typed) =
    Morphism.id S := Morphism.ext (funext fun _ => rfl)

theorem reflexivity_whole : (reflexivity over index start typed).thenMap (whole over index start typed) =
    constantStart start := Morphism.ext (funext fun _ => rfl)

/-- Name an existing whole proof on its original parameter, fixed
    lower member and entire dependent base path. -/
def name {T : Shape P} (parameter : Morphism T S) (proof : Morphism T (pathShape E))
    (lowerNamed : proof.thenMap (endpointMorphism E false) = parameter.thenMap start)
    (fixedIndex : proof.thenMap (pathMorphism over) = parameter.thenMap (projected index)) :
    Morphism T (based over index start typed) :=
  lift (request over index start typed) (lower over) parameter proof fun X =>
    Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
      (congrArg (fun move => (move.map X).apply point) lowerNamed).symm
      (congrArg (fun move => (move.map X).apply point) fixedIndex).symm)

private abbrev alongArgument := (argument over index start typed).thenMap (constantMorphism S)

private abbrev alongProof := (whole over index start typed).thenMap (connection E)

private theorem contraction_fits :
    (alongArgument over index start typed).thenMap (pathMorphism (request over index start typed)) =
      (alongProof over index start typed).thenMap (pathMorphism (lower over)) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let A := S.space X
  let values := E.space X
  let base := I.space X
  let line := point.val.2
  let parameter := point.val.1
  have lowerRead : values.restrict line (CubeSub.close false) = (start.map X).apply parameter :=
    congrArg (fun request => request.val.1) point.property
  have baseRead : (over.map X).apply line = base.restrict ((index.map X).apply parameter) CubeSub.weaken :=
    congrArg (fun request => request.val.2) point.property
  apply Subtype.ext
  apply Prod.ext
  · change (start.map X).apply (A.restrict parameter CubeSub.weaken) =
      values.restrict (values.restrict line (Connection.diagonal d)) (CubeSub.close false)
    exact ((values.compose line (Connection.diagonal d) (CubeSub.close false)).trans
      ((values.congruent line Connection.diagonal_lower).trans
        ((values.compose line (CubeSub.close false) CubeSub.weaken).symm.trans
          ((congrArg (fun entry => values.restrict entry CubeSub.weaken) lowerRead).trans
            ((start.map X).natural parameter CubeSub.weaken))))).symm
  · let atIndex := (index.map X).apply parameter
    change base.restrict ((index.map X).apply (A.restrict parameter CubeSub.weaken)) CubeSub.weaken =
      (over.map X).apply (values.restrict line (Connection.diagonal d))
    exact (((over.map X).natural line (Connection.diagonal d)).symm.trans
      ((congrArg (fun entry => base.restrict entry (Connection.diagonal d)) baseRead).trans
        ((base.compose atIndex CubeSub.weaken (Connection.diagonal d)).trans
          ((base.compose atIndex CubeSub.weaken CubeSub.weaken).symm.trans
            (congrArg (fun entry => base.restrict entry CubeSub.weaken)
              ((index.map X).natural parameter CubeSub.weaken)))))).symm

/-- The based argument contracts by the actual connection. The
    original parameter stays fixed and the two inner axes commute with
    exterior prefix motion. -/
def contraction : Morphism (based over index start typed) (pathShape (based over index start typed)) :=
  pair (request over index start typed) (lower over) (alongArgument over index start typed)
    (alongProof over index start typed) (contraction_fits over index start typed)

theorem contraction_argument :
    (contraction over index start typed).thenMap (pathMorphism (argument over index start typed)) =
      (argument over index start typed).thenMap (constantMorphism S) := Morphism.ext (funext fun _ => rfl)

theorem contraction_whole :
    (contraction over index start typed).thenMap (pathMorphism (whole over index start typed)) =
      (whole over index start typed).thenMap (connection E) := Morphism.ext (funext fun _ => rfl)

theorem contraction_false :
    (contraction over index start typed).thenMap (endpointMorphism (based over index start typed) false) =
      (argument over index start typed).thenMap (reflexivity over index start typed) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext (restrict_weaken_close (S.space X) point.val.1 false)
    ((congrArg (fun move => (move.map X).apply point.val.2) (connection_false E)).trans
      (congrArg (fun value => (E.space X).restrict value CubeSub.weaken) (congrArg (fun item => item.val.1) point.property))))

theorem contraction_true :
    (contraction over index start typed).thenMap (endpointMorphism (based over index start typed) true) =
      Morphism.id (based over index start typed) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext (restrict_weaken_close (S.space X) point.val.1 true)
    (congrArg (fun move => (move.map X).apply point.val.2) (connection_true E)))

/-- Reflexive arguments have a constant complete contraction. -/
theorem contraction_reflexivity :
    (reflexivity over index start typed).thenMap (contraction over index start typed) =
      (reflexivity over index start typed).thenMap (constantMorphism (based over index start typed)) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext rfl (congrArg (fun move => (move.map X).apply ((start.map X).apply point))
    (SignatureNativePrefixPathConnections.connection_constant E)))

def generated (parameters : Generated P S) (members : Generated P E) (indices : Generated P I) :
    Generated P (based over index start typed) :=
  SignatureNativePrefixFillerArities.generated over start (projected index) (cap_over over index start typed)
    parameters members indices

def argumentUniform (X : C.Obj) (kan : Kan Cofibrations.original (over.map X)) :
    UniformFillers (over := (argument over index start typed).map X) Cofibrations.original :=
  SignatureNativePrefixFillerArities.argumentUniform over start (projected index) (cap_over over index start typed) X kan

end
end NatCubical.Glue.Sections.SignatureNativePrefixBasedContext
