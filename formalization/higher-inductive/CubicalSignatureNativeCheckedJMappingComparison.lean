import CubicalSignatureNativeSmallGuardedOrdinaryMapping
import CubicalSignatureNativeFullGuardedJInstallation
import CubicalSignatureNativeFullGuardedJAttachment
import CubicalSignatureNativeSignedAttachmentMotion

namespace NatCubical.Glue.Sections.SignatureNativeCheckedJMappingComparison

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeFullGuardedJReflexivity (rule resolution presentation proofValue proofValue_over)
open SignatureNativeFullGuardedJSmallness (fullResolutionSmall)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixGuardedEndpoints (Model Arrow)
open SignatureNativePrefixGuardedCellAttachment (attached includeGuard guardValue seedOver index fits base sourceRead preserves_iff oldLeg newLeg)
open SignatureNativeSmallGuardedCellCompletion (checkedIdentity coherentComparison)
open SignatureNativePrefixGuardedCellFree (targetFibre pulledRequest pulledRequest_reads)
open SignatureNativePrefixRelativeMapSpaces (Space fromZero atZero)
open SignatureNativePrefixCellFreeComparison (restrictionMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixRecursiveCellTower.Directed (WeakLaws)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (ContractedFibres UniformFillers)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeAttachmentCylinder (toVertex)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base)

private abbrev authored := rule earlier face

/-- The actual installed rule has a model at each old object, using
    the checked reflexive section of its compact identity. -/
def reflexivityModel (X : P.models.Obj) : Model (authored earlier face) :=
  ⟨X, (proofValue earlier face).map X, congrArg (fun map => map.map X) (proofValue_over earlier face), rfl⟩

/-- The literal model at this constructor respects every earlier
    arrow, including both native coordinates used by its identity. -/
def reflexivityArrow {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    Arrow (reflexivityModel earlier face X) (reflexivityModel earlier face Y) :=
  ⟨f, (proofValue earlier face).natural f⟩

variable (source target : Model (authored earlier face)) (f : P.models.Hom source.old target.old)

abbrev ArrowAt := {arrow : Arrow source target // arrow.old = f}

private abbrev targetDisplay := targetFibre (authored earlier face) source.old target f
private abbrev sourceBase := base (authored earlier face) source.old
private abbrev targetInSlice := (targetDisplay earlier face source target f).family.projection

private abbrev liftAt := ((presentation earlier face).family target.old).family.reindexLift
  (((resolution earlier face).arity).change f)

private abbrev pullRead := (((presentation earlier face).family target.old).family.reindexFamilyMap
  (((resolution earlier face).arity).change f)).value

private abbrev mappedSource :=
  (sourceRead (authored earlier face) source).value.thenMap ((presentation earlier face).endpoint.change f).value

private theorem source_over {d : Nat} (point : (attached (authored earlier face) source.old).At d) :
    ((presentation earlier face).family target.old).family.projection.apply ((mappedSource earlier face source target f).apply point) =
      (((resolution earlier face).arity).change f).apply ((sourceBase earlier face source).apply point) :=
  (((presentation earlier face).endpoint.change f).over ((sourceRead (authored earlier face) source).value.apply point)).trans
    (congrArg (((resolution earlier face).arity).change f).apply ((sourceRead (authored earlier face) source).over point))

/-- Pull the old source model's actual attachment map along the same
    f as the target request. Both read the same old seed map. -/
def sourceRequest : FamilyMap (sourceBase earlier face source) (targetInSlice earlier face source target f) (Map.identityMap _) :=
  ⟨liftMap (liftAt earlier face source target f) (sourceBase earlier face source) (mappedSource earlier face source target f)
      (source_over earlier face source target f),
    fun point => (liftAt earlier face source target f).lift_parameter _ _ (source_over earlier face source target f point)⟩

theorem sourceRequest_reads :
    (sourceRequest earlier face source target f).value.thenMap (pullRead earlier face source target f) =
      mappedSource earlier face source target f :=
  Map.equal_of_apply_eq fun point =>
    (liftAt earlier face source target f).lift_value _ _ (source_over earlier face source target f point)

private abbrev targetRequest := pulledRequest (authored earlier face) source.old target f

/-- Equality of the two ordinary attachment requests is exactly the
    native checked constructor equation over the earlier arrow. -/
theorem requests_agree_iff :
    (sourceRequest earlier face source target f).value = (targetRequest earlier face source target f).value ↔
      Nonempty (ArrowAt earlier face source target f) := by
  constructor
  · intro same
    have triangle := (sourceRequest_reads earlier face source target f).symm.trans
      ((congrArg (fun map => map.thenMap (pullRead earlier face source target f)) same).trans
        (pulledRequest_reads (authored earlier face) source.old target f))
    exact ⟨⟨⟨f, (preserves_iff (authored earlier face) target source f).mpr triangle⟩, rfl⟩⟩
  · rintro ⟨⟨⟨arrow, preserve⟩, rfl⟩⟩
    have triangle := (preserves_iff (authored earlier face) target source arrow).mp preserve
    apply Map.equal_of_apply_eq
    intro d point
    apply (liftAt earlier face source target arrow).ext
    · exact ((sourceRequest earlier face source target arrow).over point).trans
        ((targetRequest earlier face source target arrow).over point).symm
    · exact congrArg (fun map => map.apply point)
        ((sourceRequest_reads earlier face source target arrow).trans
          (triangle.trans (pulledRequest_reads (authored earlier face) source.old target arrow).symm))

private abbrev rawMaps := Space (sourceBase earlier face source) (targetInSlice earlier face source target f)

private abbrev pointMap (map : FamilyMap (sourceBase earlier face source) (targetInSlice earlier face source target f)
    (Map.identityMap _)) : (rawMaps earlier face source target f).At 0 :=
  fromZero _ _ ⟨map.value, Map.equal_of_apply_eq map.over⟩

private abbrev sourcePoint := pointMap earlier face source target f (sourceRequest earlier face source target f)
private abbrev targetPoint := pointMap earlier face source target f (targetRequest earlier face source target f)

private theorem points_agree_iff :
    sourcePoint earlier face source target f = targetPoint earlier face source target f ↔
      Nonempty (ArrowAt earlier face source target f) := by
  refine (Iff.intro ?_ ?_).trans (requests_agree_iff earlier face source target f)
  · intro same
    exact congrArg (fun cube => (atZero (sourceBase earlier face source) (targetInSlice earlier face source target f) cube).val) same
  · intro same
    exact congrArg (fromZero (sourceBase earlier face source) (targetInSlice earlier face source target f))
      (Subtype.ext same)

variable (siteSmall : Small.{u} (site.input.space source.old))
  (totalSmall : Small.{u} (P.carrier.obj source.old).total.family.total)

private abbrev bound := fullResolutionSmall earlier face source.old siteSmall totalSmall

abbrev replacement := checkedIdentity earlier face source.old (bound earlier face source siteSmall totalSmall)

private abbrev completeBase := (replacement earlier face source siteSmall totalSmall).family.family.projection

abbrev restriction :=
  restrictionMap (includeGuard (authored earlier face) source.old) (guardValue (authored earlier face) source.old)
    (seedOver (entry := (presentation earlier face).endpoint) source.old) (index (authored earlier face) source.old)
    (fits (authored earlier face) source.old) (completeBase earlier face source siteSmall totalSmall)
    (targetInSlice earlier face source target f) (replacement earlier face source siteSmall totalSmall).unitMap

private def constantPoint {S : Context.{u}} (point : S.At 0) : Map onePoint.{u+1} S where
  apply {d} _ := S.restrict point (Fin.elim0 : CubeSub 0 d)
  natural _ sub := (S.compose point Fin.elim0 sub).trans (congrArg (S.restrict point) (funext fun index => index.elim0))

private theorem constantPoint_injective {S : Context.{u}} {rank : Nat} :
    Function.Injective (fun point : S.At 0 => (constantPoint point).apply (d := rank) PUnit.unit) := by
  intro left right same
  let close : CubeSub rank 0 := fun _ => .bottom
  have comp : CubeSub.thenDo (Fin.elim0 : CubeSub 0 rank) close = CubeSub.identity := funext fun index => index.elim0
  have recover (point : S.At 0) : S.restrict ((constantPoint point).apply (d := rank) PUnit.unit) close = point :=
    (S.compose point Fin.elim0 close).trans ((congrArg (S.restrict point) comp).trans (S.identity point))
  exact (recover left).symm.trans ((congrArg (fun cube => S.restrict cube close) same).trans (recover right))

private abbrev sourceConstant {rank : Nat} :=
  (constantPoint (sourcePoint earlier face source target f)).apply (d := rank) PUnit.unit
private abbrev targetConstant {rank : Nat} :=
  (constantPoint (targetPoint earlier face source target f)).apply (d := rank) PUnit.unit

/-- A higher extension keeps both specified strict source and target
    seed/cell requests, on the entire original attachment. -/
def extensions : Context.{u} :=
  Face.context {
    holds := fun cube =>
      (restriction earlier face source target f siteSmall totalSmall).apply cube = sourceConstant earlier face source target f ∧
      (restriction earlier face source target f siteSmall totalSmall).apply cube = targetConstant earlier face source target f
    stable := by
      intro d e cube read sub
      let rest := restriction earlier face source target f siteSmall totalSmall
      exact ⟨(rest.natural cube sub).symm.trans ((congrArg (fun value => (rawMaps earlier face source target f).restrict value sub)
        read.1).trans ((constantPoint (sourcePoint earlier face source target f)).natural PUnit.unit sub)),
        (rest.natural cube sub).symm.trans ((congrArg (fun value => (rawMaps earlier face source target f).restrict value sub)
        read.2).trans ((constantPoint (targetPoint earlier face source target f)).natural PUnit.unit sub))⟩ }

variable {test : Tests.{u}} (clock : Laws test) (weak : WeakLaws (fun {_ _} map => test.weak map))
  (lifting : TestLifting test) (cartesian : CartesianUnion test)
  (fibrant : test.relative (targetInSlice earlier face source target f))

private abbrev compare : ContractedFibres (restriction earlier face source target f siteSmall totalSmall) :=
  coherentComparison (authored earlier face) source.old (bound earlier face source siteSmall totalSmall)
    (bound earlier face source siteSmall totalSmall) target f clock weak lifting cartesian fibrant

include clock weak lifting cartesian fibrant in
theorem extensions_nonempty_iff (rank : Nat) :
    Nonempty ((extensions earlier face source target f siteSmall totalSmall).At rank) ↔
      Nonempty (ArrowAt earlier face source target f) := by
  rw [← points_agree_iff]
  constructor
  · rintro ⟨⟨_, readSource, readTarget⟩⟩
    exact constantPoint_injective (readSource.symm.trans readTarget)
  · intro agrees
    have names : sourceConstant earlier face source target f (rank := rank) = targetConstant earlier face source target f :=
      congrArg (fun zero => (constantPoint zero).apply (d := rank) PUnit.unit) agrees
    let compare := compare earlier face source target f siteSmall totalSmall clock weak lifting cartesian fibrant
    let fixed := targetConstant earlier face source target f (rank := rank)
    exact ⟨⟨compare.centre.apply fixed, (compare.sectionAt fixed).trans names.symm, compare.sectionAt fixed⟩⟩

variable (arrow : ArrowAt earlier face source target f)

private def compatibleCentre : Map onePoint.{u+1} (extensions earlier face source target f siteSmall totalSmall) where
  apply {rank} _ := by
    let compared := compare earlier face source target f siteSmall totalSmall clock weak lifting cartesian fibrant
    let fixed := targetConstant earlier face source target f (rank := rank)
    have same : sourceConstant earlier face source target f = fixed :=
      congrArg (fun point => (constantPoint point).apply (d := rank) PUnit.unit)
        ((points_agree_iff earlier face source target f).mpr ⟨arrow⟩)
    exact ⟨compared.centre.apply fixed, (compared.sectionAt fixed).trans same.symm, compared.sectionAt fixed⟩
  natural _ sub := by
    let compared := compare earlier face source target f siteSmall totalSmall clock weak lifting cartesian fibrant
    exact Subtype.ext ((compared.centre.natural _ sub).trans
      (congrArg compared.centre.apply ((constantPoint (targetPoint earlier face source target f)).natural PUnit.unit sub)))

/-- Over an actual strict constructor arrow, the full space of small
    completion extensions preserving the original source and target
    requests is contractible. -/
def extensionsContracted : ContractedFibres (toVertex (extensions earlier face source target f siteSmall totalSmall)) where
  centre := compatibleCentre earlier face source target f siteSmall totalSmall clock weak lifting cartesian fibrant arrow
  sectionAt _ := rfl
  line point := by
    let compared := compare earlier face source target f siteSmall totalSmall clock weak lifting cartesian fibrant
    let named := compared.line point.val
    have lowerSource := (compared.overLine point.val).trans
      ((congrArg (fun cube => (rawMaps earlier face source target f).restrict cube CubeSub.weaken) point.property.1).trans
        ((constantPoint (sourcePoint earlier face source target f)).natural PUnit.unit CubeSub.weaken))
    have lowerTarget := (compared.overLine point.val).trans
      ((congrArg (fun cube => (rawMaps earlier face source target f).restrict cube CubeSub.weaken) point.property.2).trans
        ((constantPoint (targetPoint earlier face source target f)).natural PUnit.unit CubeSub.weaken))
    exact ⟨named, lowerSource, lowerTarget⟩
  overLine _ := rfl
  lower point := by
    let compared := compare earlier face source target f siteSmall totalSmall clock weak lifting cartesian fibrant
    exact Subtype.ext ((compared.lower point.val).trans (congrArg compared.centre.apply point.property.2))
  upper point := by
    apply Subtype.ext
    exact (compare earlier face source target f siteSmall totalSmall clock weak lifting cartesian fibrant).upper point.val
  natural point sub := by
    apply Subtype.ext
    exact (compare earlier face source target f siteSmall totalSmall clock weak lifting cartesian fibrant).natural point.val sub

section Native

/-- Restriction of the actual small replacement has uniform lifts
    against original CCHM faces in the chosen Kan target. -/
def restrictionUniform :
    UniformFillers (over := restriction earlier face source target f siteSmall totalSmall) Cofibrations.original :=
  SignatureNativeSmallGuardedOrdinaryMapping.uniform (authored earlier face) source.old
    (bound earlier face source siteSmall totalSmall) (bound earlier face source siteSmall totalSmall) target f

variable (strictArrow : ArrowAt earlier face source target f)

private abbrev fixedRequest := constantPoint (targetPoint earlier face source target f)

private abbrev requestFibre :=
  (restriction earlier face source target f siteSmall totalSmall).pullback (fixedRequest earlier face source target f)

include strictArrow in
private theorem sameRequest {rank : Nat} :
    sourceConstant earlier face source target f (rank := rank) = targetConstant earlier face source target f :=
  congrArg (fun point => (constantPoint point).apply (d := rank) PUnit.unit)
    ((points_agree_iff earlier face source target f).mpr ⟨strictArrow⟩)

private def intoRequestFibre :
    Map (extensions earlier face source target f siteSmall totalSmall)
      (requestFibre earlier face source target f siteSmall totalSmall) where
  apply cube := ⟨(PUnit.unit, cube.val), cube.property.2⟩
  natural _ _ := rfl

private def fromRequestFibre :
    Map (requestFibre earlier face source target f siteSmall totalSmall)
      (extensions earlier face source target f siteSmall totalSmall) where
  apply cube :=
    ⟨cube.val.2, cube.property.trans (sameRequest earlier face source target f strictArrow).symm, cube.property⟩
  natural _ _ := rfl

/-- Pull the native uniform restriction back along the constant checked
    request. The second request agrees by the actual constructor
    equation, so this lifts every original face of compatible extensions. -/
def extensionsUniform :
    UniformFillers (over := toVertex (extensions earlier face source target f siteSmall totalSmall)) Cofibrations.original :=
  UniformFillers.retract
    (larger := (restriction earlier face source target f siteSmall totalSmall).pullbackProjection
      (fixedRequest earlier face source target f))
    { intoDomain := intoRequestFibre earlier face source target f siteSmall totalSmall
      backDomain := fromRequestFibre earlier face source target f siteSmall totalSmall strictArrow
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare cube := by
        change PUnit.unit = (cube.val.1 : PUnit)
        cases cube.val.1
        rfl
      domainCancel _ := rfl
      baseCancel _ := rfl }
    ((restrictionUniform earlier face source target f siteSmall totalSmall).pullback
      (fixedRequest earlier face source target f))

/-- The compatible ordinary extensions of a fixed native arrow have
    a cubical contraction from the chosen CCHM operations alone. -/
def extensionsContractedNative :
    ContractedFibres (toVertex (extensions earlier face source target f siteSmall totalSmall)) :=
  (extensionsUniform earlier face source target f siteSmall totalSmall strictArrow).contractedFibres

/-- The original native arrow exists exactly when there is a
    compatible ordinary extension cube, in any prescribed rank. -/
theorem extensions_native_nonempty_iff (rank : Nat) :
    Nonempty ((extensions earlier face source target f siteSmall totalSmall).At rank) ↔
      Nonempty (ArrowAt earlier face source target f) := by
  constructor
  · rintro ⟨⟨_, readSource, readTarget⟩⟩
    exact (points_agree_iff earlier face source target f).mp
      (constantPoint_injective (readSource.symm.trans readTarget))
  · rintro ⟨arrow⟩
    exact ⟨(extensionsContractedNative earlier face source target f siteSmall totalSmall arrow).centre.apply
      (d := rank) PUnit.unit⟩

end Native

section FixedDisplay

open SignatureNativePrefixGuardedCellFree (Replacement seedUnit cellUnit)

variable (X : P.models.Obj) (display : Replacement (authored earlier face) X)

/-- Keep the canonical old reflexive proof in the widened display. -/
def originalSection : Map ((resolution earlier face).arity.space X) display.family.family.total :=
  ((proofValue earlier face).map X).thenMap (seedUnit (authored earlier face) X display)

/-- Keep the new free constructor as a separate section of the same
    widened compact proof family. -/
abbrev generatedSection := cellUnit (authored earlier face) X display

theorem originalSection_guard :
    (includeGuard (authored earlier face) X).thenMap (originalSection earlier face X display) =
      (includeGuard (authored earlier face) X).thenMap (generatedSection earlier face X display) :=
  congrArg (fun map => map.thenMap display.unitMap.value)
    (SignatureNativePrefixCellAttachment.glue (includeGuard (authored earlier face) X) (guardValue (authored earlier face) X))

theorem generatedSection_distinct {d : Nat} (cube : ((resolution earlier face).arity.space X).At d)
    (inactive : ¬ face.Holds (((authored earlier face).parameter.map X).apply cube)) :
    (generatedSection earlier face X display).apply cube ≠ (originalSection earlier face X display).apply cube :=
  SignatureNativeFullGuardedJAttachment.replacement_cell_ne_seed earlier face X display.unitMap.value display.monic
    cube inactive (((proofValue earlier face).map X).apply cube)

/-- A fixed-display arrow preserving the entire old seed cannot send
    its retained proof to the new generator at an inactive probe. -/
theorem no_old_to_generated {d : Nat} (cube : ((resolution earlier face).arity.space X).At d)
    (inactive : ¬ face.Holds (((authored earlier face).parameter.map X).apply cube)) :
    ¬ ∃ (map : FamilyMap display.family.family.projection display.family.family.projection (Map.identityMap _)),
      (seedUnit (authored earlier face) X display).thenMap map.value = seedUnit (authored earlier face) X display ∧
      (originalSection earlier face X display).thenMap map.value = generatedSection earlier face X display := by
  rintro ⟨map, seed, constructor⟩
  have retains := congrArg ((proofValue earlier face).map X).thenMap seed
  exact generatedSection_distinct earlier face X display cube inactive
    (congrArg (fun move => move.apply cube) (constructor.symm.trans retains))

end FixedDisplay

end
end NatCubical.Glue.Sections.SignatureNativeCheckedJMappingComparison
