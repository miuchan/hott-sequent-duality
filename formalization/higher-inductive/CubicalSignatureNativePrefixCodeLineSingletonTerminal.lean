import CubicalSignatureNativePrefixCodeLineUnitPullbacks
import CubicalSignatureNativePrefixMemberIdentityTerminal
import CubicalSignatureNativeMixedCodeLineNamedExtension

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineSingletonTerminal

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLineLimits (extendedCarrier)
open SignatureNativePrefixMatchingLimits (Terminal)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativePrefixCodeLineUnitPullbacks (unit_ext preserves_thin)
open SignatureNativeSignedDisplayRealignment (EndpointIso fibrant fibrant_atEnd wholeIso wholeIso_over)
open SignatureNativePointedRoofs (unit unitFamily)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

section Singleton

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S} (start : C.Obj)
  (endFibres : ∀ side, SingletonAlong ((ends side).family start).family.projection
    (Map.identityMap (S.space start)))

private abbrev whole := unitFamily ((cylinder S).space start)
private abbrev chosen (side : Bool) := (ends side).family start

private def compare (side : Bool) : EndpointIso (whole (S := S) start).family (fun tag => (chosen (ends := ends) start tag).family) side :=
  let original := ((whole (S := S) start).reindex ((signed S side).map start)).family
  let name := endFibres side
  let target := (chosen (ends := ends) start side).family
  { iso := {
      forward := original.projection.thenMap name.sectionMap
      backward := target.projection.thenMap (unit (S.space start)).point
      backward_forward point := unit_ext (congrArg (fun map => map.apply point.1) name.section_over)
      forward_backward point := name.thin point.1 (congrArg (fun map => map.apply point.1) name.section_over) rfl }
    over := Map.equal_of_apply_eq fun point => congrArg (fun map => map.apply point.1) name.section_over }

/-- A singleton whole line has the original two signed families with
    their chosen Kan operations at the specified old object. -/
def atObject : Model ends where
  native := ⟨start, fibrant (whole (S := S) start) (fun side => (chosen (ends := ends) start side).family)
    (compare start endFibres)⟩
  atEnd side := fibrant_atEnd (whole (S := S) start) (chosen (ends := ends) start) (compare start endFibres) side
    (preserves_thin (compare start endFibres side).backwardFamily (fun {_ _ _} same => unit_ext same))

private abbrev retained := wholeIso (whole (S := S) start).family (fun side => (chosen (ends := ends) start side).family)
  (compare start endFibres)

def atObjectSingleton : SingletonAlong (atObject start endFibres).native.projection
    (Map.identityMap ((cylinder S).space start)) where
  chosen point := ⟨(retained start endFibres).forward.apply ⟨point, PUnit.unit⟩, rfl⟩
  thin := by
    intro d point first next atFirst atNext
    let chart := retained start endFibres
    have reads (value : (atObject start endFibres).native.total.At d) :
        (chart.backward.apply value).1 = value.1 := congrArg Sigma.fst (chart.forward_backward value)
    have equal : chart.backward.apply first = chart.backward.apply next :=
      unit_ext ((reads first).trans (atFirst.trans (atNext.symm.trans (reads next).symm)))
    exact (chart.forward_backward first).symm.trans
      ((congrArg chart.forward.apply equal).trans (chart.forward_backward next))

end Singleton

section TerminalLine

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S} (prior : Terminal carrier)
  (terminalEnds : ∀ side, SingletonAlong ((ends side).family prior.obj).family.projection
    (Map.identityMap (S.space prior.obj)))

def model : Model ends := atObject prior.obj terminalEnds

private abbrev singleton := atObjectSingleton prior.obj terminalEnds

variable (X : Model ends)

private def wholeArrow : SignatureNativePrefixUniverseModels.Arrow X.native (model prior terminalEnds).native where
  old := prior.arrow X.old
  value := ⟨(X.native.projection.thenMap ((cylinder S).change (prior.arrow X.old))).thenMap
    (singleton prior terminalEnds).sectionMap, fun point =>
      congrArg (fun map => map.apply (((cylinder S).change (prior.arrow X.old)).apply point.1))
        (singleton prior terminalEnds).section_over⟩

/-- The strict arrow into the terminal cylinder respects the actual
    inclusions because both sides lie over the same signed parameter. -/
def arrow : Arrow X (model prior terminalEnds) where
  native := wholeArrow prior terminalEnds X
  atEnd side := Map.equal_of_apply_eq fun point => by
    let f := prior.arrow X.old
    let base := ((ends side).family X.old).family.projection.apply point
    let expected := ((signed S side).map prior.obj).apply ((S.change f).apply base)
    apply (singleton prior terminalEnds).thin expected
    · exact ((wholeArrow prior terminalEnds X).value.over ((X.includeEnd side).value.apply point)).trans
        ((congrArg ((cylinder S).change f).apply ((X.includeEnd side).over point)).trans
          (congrArg (fun map => map.apply base) ((signed S side).natural f)))
    · exact (((model prior terminalEnds).includeEnd side).over (((ends side).change f).value.apply point)).trans
        (congrArg ((signed S side).map prior.obj).apply (((ends side).change f).over point))

private theorem arrow_unique (other : Arrow X (model prior terminalEnds)) : other = arrow prior terminalEnds X := by
  apply Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext (prior.unique other.native.old)
  apply Map.equal_of_apply_eq
  intro d point
  let expected := ((cylinder S).change (prior.arrow X.old)).apply point.1
  apply (singleton prior terminalEnds).thin expected
  · exact (other.native.value.over point).trans
      (congrArg (fun f => ((cylinder S).change f).apply point.1) (prior.unique other.native.old))
  · exact (wholeArrow prior terminalEnds X).value.over point

def terminal : Terminal (extendedCarrier ends) where
  obj := model prior terminalEnds
  arrow := arrow prior terminalEnds
  unique f := arrow_unique prior terminalEnds _ f
  fibration X := prior.fibration X.old
  sectionMap := prior.sectionMap
  section_over := prior.section_over
  retract := prior.retract

private def matchingIso : Iso ((cylinder S).space X.old) (matchingTarget (arrow prior terminalEnds X).native) where
  forward := ⟨fun point => ⟨((singleton prior terminalEnds).sectionMap.apply
    (((cylinder S).change (prior.arrow X.old)).apply point), point),
      (congrArg (fun map => map.apply (((cylinder S).change (prior.arrow X.old)).apply point))
        (singleton prior terminalEnds).section_over).symm⟩,
    fun point sub => Subtype.ext (Prod.ext
      ((((cylinder S).change (prior.arrow X.old)).thenMap (singleton prior terminalEnds).sectionMap).natural point sub) rfl)⟩
  backward := ((cylinder S).change (prior.arrow X.old)).pullbackForget (model prior terminalEnds).native.projection
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext
    ((singleton prior terminalEnds).thin _
      (congrArg (fun map => map.apply (((cylinder S).change (prior.arrow X.old)).apply point.val.2))
        (singleton prior terminalEnds).section_over) point.property.symm) rfl)

/-- The relative matching map is the source projection followed by the
    strict arity isomorphism induced by the terminal singleton. -/
def matchingKan : Kan Cofibrations.original (matchingMap (arrow prior terminalEnds X).native) := by
  let chart := matchingIso prior terminalEnds X
  let uniform : UniformFillers (over := chart.forward) Cofibrations.original :=
    UniformFillers.retract (larger := Map.identityMap _) {
      intoDomain := chart.forward
      backDomain := chart.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare := chart.forward_backward
      domainCancel := chart.backward_forward
      baseCancel _ := rfl } (UniformFillers.identity _ Cofibrations.original)
  exact DependentSum.composedKan uniform.kan X.native.family.kan

end TerminalLine

section Prefix

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedCodeLineNamedExtension (TerminalChoice)

noncomputable def choice {B : Context.{u}} (old : Prefix B) {S : Shape old.paths}
    (ends : Bool → Endpoint S)
    (fibres : ∀ side, SingletonAlong ((ends side).family old.terminal.obj).family.projection
      (Map.identityMap (S.space old.terminal.obj))) : TerminalChoice old ends where
  terminal := terminal old.terminal fibres
  fibration X := ⟨old.terminalFib X.old, matchingKan old.terminal fibres X⟩

end Prefix

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineSingletonTerminal
