import CubicalSignatureNativeAlgebraMaps
import CubicalSmallDisplayedPaths
import CubicalPresheafSigmaBaseChange
import CubicalSignatureBrownMappingPathFibration
import CubicalSignatureKaposiKovacsDisplayedExternal

namespace NatCubical.Glue.Sections.SignatureNativeUniverseMappingPaths

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open SignatureNativeAlgebraMaps (UniverseField)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {source target : Fibrant.{u+1,u} B}
  (f : FamilyMap source.family.projection target.family.projection (Map.identityMap B))

abbrev paired (source target : Fibrant.{u+1,u} B) : Fibrant.{u+1,u} B :=
  source.sigma (target.reindex source.family.projection)

private def flatten {ambient : Context.{u}} (first : Displayed.{u+1,u} ambient)
    (second : Displayed.{u+1,u} first.total) : Map second.total (first.sigma second).total :=
  ⟨fun value => ⟨value.1.1, ⟨value.1.2, value.2⟩⟩, fun _ _ => rfl⟩

def leftPoint : Map (paired source target).family.total source.family.total :=
  ⟨fun point => ⟨point.1, point.2.1⟩, fun _ _ => rfl⟩

def rightPoint : Map (paired source target).family.total target.family.total :=
  (source.family.sigmaNested (target.reindex source.family.projection).family).value.thenMap
    (target.family.reindexFamilyMap source.family.projection).value

private def pairSection : Map source.family.total (paired source target).family.total :=
  (liftMap (target.family.reindexLift source.family.projection) (Map.identityMap _) f.value f.over).thenMap
    (flatten source.family (target.reindex source.family.projection).family)

private theorem pairSection_left {d : Nat} (point : source.family.total.At d) :
    (leftPoint (source := source) (target := target)).apply ((pairSection f).apply point) = point :=
  rfl

private theorem pairSection_right {d : Nat} (point : source.family.total.At d) :
    (rightPoint (source := source) (target := target)).apply ((pairSection f).apply point) = f.value.apply point :=
  (target.family.reindexLift source.family.projection).lift_value point (f.value.apply point) (f.over point)

/-- The path over the constant base line has the actual lower endpoint
    given by the native map and an independently variable upper endpoint. -/
def line : PathLine (paired source target).family.total target.family.projection where
  line point := B.restrict point.1 CubeSub.weaken
  natural point sub := restrict_weaken_lift B point.1 sub
  endpoint side := if side then rightPoint else leftPoint.thenMap f.value
  endpoint_at side point := by
    cases side
    · exact (f.over (leftPoint.apply point)).trans (restrict_weaken_close B point.1 false).symm
    · exact (restrict_weaken_close B point.1 true).symm

abbrev smallPath := SmallDisplayedPaths.fibrant target (line f)

/-- The family of triples has small fibres even when the external
    parameter context lies in the ambient large universe. -/
abbrev triples : Fibrant.{u+1,u} B := (paired source target).sigma (smallPath f)

def pairOf : Map (triples f).family.total (paired source target).family.total :=
  ⟨fun point => ⟨point.1, point.2.1⟩, fun _ _ => rfl⟩

def first : FamilyMap (triples f).family.projection source.family.projection (Map.identityMap B) :=
  ⟨(pairOf f).thenMap leftPoint, fun _ => rfl⟩

def last : FamilyMap (triples f).family.projection target.family.projection (Map.identityMap B) :=
  ⟨(pairOf f).thenMap rightPoint, fun _ => rfl⟩

private def constantPath {d : Nat} (point : source.family.total.At d) : (line f).Member ((pairSection f).apply point) where
  value := target.family.total.restrict (f.value.apply point) CubeSub.weaken
  atLine := (target.family.projection.natural (f.value.apply point) CubeSub.weaken).symm.trans
    (congrArg (fun base => B.restrict base CubeSub.weaken) (f.over point))
  endpoint side := by
    cases side
    · exact (restrict_weaken_close target.family.total (f.value.apply point) false).trans
        (congrArg f.value.apply (pairSection_left f point)).symm
    · exact (restrict_weaken_close target.family.total (f.value.apply point) true).trans (pairSection_right f point).symm

private def wideGraph : Map source.family.total (line f).displayed.total where
  apply point := ⟨(pairSection f).apply point, constantPath f point⟩
  natural point sub := by
    let named := (pairSection f).natural point sub
    apply Sigma.ext named
    apply PathLine.Member.heq_value named
    exact (restrict_weaken_lift target.family.total (f.value.apply point) sub).trans
      (congrArg (fun output => target.family.total.restrict output CubeSub.weaken) (f.value.natural point sub))

/-- The graph uses the constant actual target path at the selected value of f. -/
def graph : FamilyMap source.family.projection (triples f).family.projection (Map.identityMap B) :=
  ⟨(wideGraph f).thenMap ((SmallDisplayedPaths.decodeMap target (line f)).thenMap
    (flatten (paired source target).family (smallPath f).family)), fun _ => rfl⟩

theorem graph_first : (graph f).thenFamily (first f) = FamilyMap.identityFamily source.family.projection :=
  FamilyMap.equal_of_value_eq (pairSection_left f)

theorem graph_last : (graph f).thenFamily (last f) = f :=
  FamilyMap.equal_of_value_eq (pairSection_right f)

private def nested : Map (triples f).family.total (smallPath f).family.total :=
  ((paired source target).family.sigmaNested (smallPath f).family).value

private def wide : Map (triples f).family.total (line f).displayed.total :=
  (nested f).thenMap (SmallDisplayedPaths.encodeMap target (line f))

/-- Reading the triple gives the actual whole target path, not just its two points. -/
def trajectory : RelativeMapHomotopy (triples f).family.projection target.family.projection where
  line point := ((wide f).apply point).2.value
  lineAt point := ((wide f).apply point).2.atLine
  natural point sub := congrArg (fun value => value.2.value) ((wide f).natural point sub)

theorem trajectory_first : (trajectory f).atEnd false = (first f).thenFamily f :=
  FamilyMap.equal_of_value_eq fun point => ((wide f).apply point).2.endpoint false

theorem trajectory_last : (trajectory f).atEnd true = last f :=
  FamilyMap.equal_of_value_eq fun point => ((wide f).apply point).2.endpoint true

/-- The factorization is an actual small Russell code over the same fixed base. -/
def model : UniverseField.{u} := ⟨B, (triples f).classify⟩

theorem model_family : (model f).family = triples f :=
  Russell.decodeFibrant_classify (triples f)

private def changeFamily (p q : Fibrant.{u+1,u} B) (same : p = q) :
    FamilyMap p.family.projection q.family.projection (Map.identityMap B) := by
  cases same
  exact FamilyMap.identityFamily p.family.projection

def readTriples : FamilyMap (model f).over (triples f).family.projection (Map.identityMap B) :=
  changeFamily _ _ (model_family f)

def nameTriples : FamilyMap (triples f).family.projection (model f).over (Map.identityMap B) :=
  changeFamily _ _ (model_family f).symm

private theorem changeFamily_cancel (p q : Fibrant.{u+1,u} B) (same : p = q) :
    ∀ {d} (point : p.family.total.At d),
      (changeFamily q p same.symm).value.apply ((changeFamily p q same).value.apply point) = point := by
  cases same
  intro _ _
  rfl

def nativeFirst : FamilyMap (model f).over source.family.projection (Map.identityMap B) :=
  (readTriples f).thenFamily (first f)

def nativeLast : FamilyMap (model f).over target.family.projection (Map.identityMap B) :=
  (readTriples f).thenFamily (last f)

def nativeGraph : FamilyMap source.family.projection (model f).over (Map.identityMap B) :=
  (graph f).thenFamily (nameTriples f)

theorem nativeGraph_first : (nativeGraph f).thenFamily (nativeFirst f) = FamilyMap.identityFamily source.family.projection := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg (first f).value.apply (changeFamily_cancel _ _ (model_family f).symm ((graph f).value.apply point))).trans
    (congrArg (fun map => map.value.apply point) (graph_first f))

theorem nativeGraph_last : (nativeGraph f).thenFamily (nativeLast f) = f := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg (last f).value.apply (changeFamily_cancel _ _ (model_family f).symm ((graph f).value.apply point))).trans
    (congrArg (fun map => map.value.apply point) (graph_last f))

section LowerFilling

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (endpoint relativeLower relativeLowerUniform)

private def request : Map source.family.total ((endpoint B false).pullback target.family.projection) where
  apply point := ⟨(f.value.apply point, B.restrict point.1 CubeSub.weaken),
    (restrict_weaken_close B point.1 false).trans (f.over point).symm⟩
  natural point sub := Subtype.ext (Prod.ext (f.value.natural point sub) (restrict_weaken_lift B point.1 sub))

/-- The literal lifting problem for the target line over the fixed external base. -/
abbrev literal := (relativeLower target.family.projection).pullback (request f)

private def pointPair {d : Nat} (a : source.family.total.At d) (y : target.family.total.At d)
    (over : y.1 = a.1) : (paired source target).family.total.At d :=
  (flatten source.family (target.reindex source.family.projection).family).apply
    ((target.family.reindexLift source.family.projection).lift a y over)

private theorem pointPair_left {d : Nat} (a : source.family.total.At d) (y : target.family.total.At d) (over : y.1 = a.1) :
    (leftPoint (source := source) (target := target)).apply (pointPair a y over) = a := rfl

private theorem pointPair_right {d : Nat} (a : source.family.total.At d) (y : target.family.total.At d) (over : y.1 = a.1) :
    (rightPoint (source := source) (target := target)).apply (pointPair a y over) = y :=
  (target.family.reindexLift source.family.projection).lift_value a y over

private theorem points_ext {d : Nat} {a y : (paired source target).family.total.At d}
    (left : (leftPoint (source := source) (target := target)).apply a = leftPoint.apply y)
    (right : (rightPoint (source := source) (target := target)).apply a = rightPoint.apply y) : a = y := by
  let nest := (source.family.sigmaNested (target.reindex source.family.projection).family).value
  have equal : nest.apply a = nest.apply y := (target.family.reindexLift source.family.projection).ext left right
  exact congrArg (flatten source.family (target.reindex source.family.projection).family).apply equal

private def pointPairMap {P : Context.{u}} (a : Map P source.family.total) (y : Map P target.family.total)
    (over : ∀ {d} (point : P.At d), (y.apply point).1 = (a.apply point).1) : Map P (paired source target).family.total where
  apply point := pointPair (a.apply point) (y.apply point) (over point)
  natural point sub := by
    apply points_ext
    · exact (leftPoint.natural _ sub).symm.trans
        ((congrArg (fun value => source.family.total.restrict value sub) (pointPair_left _ _ _)).trans
          ((a.natural point sub).trans (pointPair_left _ _ _).symm))
    · exact (rightPoint.natural _ sub).symm.trans
        ((congrArg (fun value => target.family.total.restrict value sub) (pointPair_right _ _ _)).trans
          ((y.natural point sub).trans (pointPair_right _ _ _).symm))

private theorem literal_base {d : Nat} (point : (literal f).At d) :
    target.family.projection.apply point.val.2 = B.restrict point.val.1.1 CubeSub.weaken :=
  congrArg (fun value => value.val.2) point.property

private theorem literal_lower {d : Nat} (point : (literal f).At d) :
    target.family.total.restrict point.val.2 (CubeSub.close false) = f.value.apply point.val.1 :=
  congrArg (fun value => value.val.1) point.property

private theorem literal_upper_at {d : Nat} (point : (literal f).At d) :
    (target.family.total.restrict point.val.2 (CubeSub.close true)).1 = point.val.1.1 :=
  (target.family.projection.natural point.val.2 (CubeSub.close true)).symm.trans
    ((congrArg (fun base => B.restrict base (CubeSub.close true)) (literal_base f point)).trans
      (restrict_weaken_close B point.val.1.1 true))

private def literalPair : Map (literal f) (paired source target).family.total :=
  pointPairMap ((relativeLower target.family.projection).pullbackProjection (request f))
    (((relativeLower target.family.projection).pullbackForget (request f)).thenMap (endpoint target.family.total true))
    (literal_upper_at f)

private def literalWide : Map (literal f) (line f).displayed.total where
  apply point := ⟨(literalPair f).apply point, {
    value := point.val.2
    atLine := literal_base f point
    endpoint side := by
      cases side
      · exact (literal_lower f point).trans (congrArg f.value.apply (pointPair_left _ _ _)).symm
      · exact (pointPair_right _ _ _).symm }⟩
  natural point sub := Sigma.ext ((literalPair f).natural point sub)
    (PathLine.Member.heq_value ((literalPair f).natural point sub) rfl)

/-- Both path presentations retain the same generalized whole line. -/
def unpack : Map (literal f) (triples f).family.total :=
  (literalWide f).thenMap ((SmallDisplayedPaths.decodeMap target (line f)).thenMap
    (flatten (paired source target).family (smallPath f).family))

def pack : Map (triples f).family.total (literal f) where
  apply point := ⟨((first f).value.apply point, (trajectory f).line point),
    Subtype.ext (Prod.ext (((wide f).apply point).2.endpoint false) ((trajectory f).lineAt point))⟩
  natural point sub := Subtype.ext (Prod.ext ((first f).value.natural point sub) ((trajectory f).natural point sub))

private theorem wide_unpack {d : Nat} (point : (literal f).At d) :
    (wide f).apply ((unpack f).apply point) = (literalWide f).apply point :=
  Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.encode_decode ((literalWide f).apply point).2))

private theorem wide_injective {d : Nat} : Function.Injective (@(wide f).apply d) := by
  intro left right same
  let read := (SmallDisplayedPaths.decodeMap target (line f)).thenMap (flatten (paired source target).family (smallPath f).family)
  have cancel (point : (triples f).family.total.At d) : read.apply ((wide f).apply point) = point := by
    exact congrArg (flatten (paired source target).family (smallPath f).family).apply
      (Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.decode_encode ((nested f).apply point).2)))
  exact (cancel left).symm.trans ((congrArg read.apply same).trans (cancel right))

theorem unpack_pack {d : Nat} (point : (triples f).family.total.At d) :
    (unpack f).apply ((pack f).apply point) = point := by
  apply wide_injective f
  refine (wide_unpack f ((pack f).apply point)).trans ?_
  have paired : (literalPair f).apply ((pack f).apply point) = ((wide f).apply point).1 := by
    apply points_ext
    · exact pointPair_left _ _ _
    · exact (pointPair_right _ _ _).trans (((wide f).apply point).2.endpoint true)
  exact Sigma.ext paired (PathLine.Member.heq_value paired rfl)

theorem pack_unpack {d : Nat} (point : (literal f).At d) :
    (pack f).apply ((unpack f).apply point) = point := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact congrArg (fun value : (line f).displayed.total.At d => value.2.value) (wide_unpack f point)

/-- The first actual endpoint admits uniform lifting against every original
    CCHM face. This is a base change of whole relative path lifting. -/
def firstUniform : UniformFillers (over := (first f).value) Cofibrations.original :=
  UniformFillers.retract (larger := (relativeLower target.family.projection).pullbackProjection (request f)) {
    intoDomain := pack f
    backDomain := unpack f
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := fun point => pointPair_left _ _ (literal_upper_at f point)
    domainCancel := unpack_pack f
    baseCancel := fun _ => rfl }
    ((relativeLowerUniform target.family.projection target.kan).pullback (request f))

def nativeFirstUniform : UniformFillers (over := (nativeFirst f).value) Cofibrations.original :=
  UniformFillers.retract (larger := (first f).value) {
    intoDomain := (readTriples f).value
    backDomain := (nameTriples f).value
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := fun point => congrArg (first f).value.apply (changeFamily_cancel _ _ (model_family f).symm point)
    domainCancel := changeFamily_cancel _ _ (model_family f)
    baseCancel := fun _ => rfl } (firstUniform f)

def nativeFirstContraction : ContractedFibres (nativeFirst f).value :=
  (nativeFirstUniform f).contractedFibres

end LowerFilling

section UpperKan

private def nestingIso {P : Context.{u}} (first : Displayed.{u+1,u} P)
    (second : Displayed.{u+1,u} first.total) : Iso (first.sigma second).total second.total :=
  ⟨(first.sigmaNested second).value, flatten first second, fun _ => rfl, fun _ => rfl⟩

private def swap (source target : Fibrant.{u+1,u} B) :
    Map (paired source target).family.total (paired target source).family.total :=
  pointPairMap rightPoint leftPoint (fun _ => rfl)

private theorem swap_left {d : Nat} (point : (paired source target).family.total.At d) :
    (leftPoint (source := target) (target := source)).apply ((swap source target).apply point) = rightPoint.apply point :=
  rfl

private theorem swap_right {d : Nat} (point : (paired source target).family.total.At d) :
    (rightPoint (source := target) (target := source)).apply ((swap source target).apply point) = leftPoint.apply point :=
  pointPair_right (source := target) (target := source) (rightPoint.apply point) (leftPoint.apply point) rfl

private theorem swap_twice {d : Nat} (point : (paired source target).family.total.At d) :
    (swap target source).apply ((swap source target).apply point) = point := by
  apply points_ext
  · exact (swap_left ((swap source target).apply point)).trans (swap_right point)
  · exact (swap_right ((swap source target).apply point)).trans (swap_left point)

private def swapIso (source target : Fibrant.{u+1,u} B) :
    Iso (paired source target).family.total (paired target source).family.total :=
  ⟨swap source target, swap target source, swap_twice, swap_twice⟩

private def rightPointKan : Kan Cofibrations.original (rightPoint (source := source) (target := target)) := by
  let iso := swapIso source target
  let lifted := source.reindex target.family.projection
  have reads : iso.over (rightPoint (source := source) (target := target)) = leftPoint (source := target) (target := source) :=
    Map.equal_of_apply_eq swap_right
  let chosen := (nestingIso target.family lifted.family).readKan (leftPoint (source := target) (target := source)) lifted.kan
  exact iso.readKan rightPoint (reads.symm ▸ chosen)

private def pairOfKan : Kan Cofibrations.original (pairOf f) :=
  (nestingIso (paired source target).family (smallPath f).family).readKan (pairOf f) (smallPath f).kan

def lastKan : Kan Cofibrations.original (last f).value :=
  DependentSum.composedKan rightPointKan (pairOfKan f)

/-- The second leg of the actual classified mapping path is a fibration. -/
def nativeLastKan : Kan Cofibrations.original (nativeLast f).value := by
  let read := (readTriples f).value
  let write := (nameTriples f).value
  let iso : Iso (model f).family.family.total (triples f).family.total := ⟨read, write,
    changeFamily_cancel _ _ (model_family f), changeFamily_cancel _ _ (model_family f).symm⟩
  have reads : iso.over (nativeLast f).value = (last f).value := Map.equal_of_apply_eq fun point =>
    congrArg (last f).value.apply (iso.forward_backward point)
  exact iso.readKan (nativeLast f).value (reads.symm ▸ lastKan f)

end UpperKan

end
end NatCubical.Glue.Sections.SignatureNativeUniverseMappingPaths
