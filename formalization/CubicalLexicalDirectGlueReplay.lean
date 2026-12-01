import CubicalLexicalDirectUniverse
import CubicalLexicalReplayContext
import CubicalLexicalGlueSubstitution
import CubicalLexicalOrdinaryReplayConstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.SubstitutionContext

open BoundSides (Dimension)

/-- Restrict to the two scoped faces used by direct Glue formation.
The induced map retains the actual source and target written guards. -/
def directGlueFace (ctx : SubstitutionContext) (guard : Dimension ctx.source.dimensionCount) : SubstitutionContext :=
  let first := (LexicalGlueSource.exterior ctx.source guard).face
  let next := (LexicalGlueSource.exterior ctx.target (guard.subst ctx.written.dimension)).face
  ⟨.face ctx.source first, .face ctx.target next, ctx.written,
    ctx.geometry.underFaceOf first next (ctx.geometry.face guard),
    ctx.sourceDecls.faceExtension first, ctx.targetDecls.faceExtension next⟩

theorem directGlueFace_projects (ctx : SubstitutionContext) (guard : Dimension ctx.source.dimensionCount) :
    (ctx.directGlueFace guard).geometry.map.thenMap (forgetFace (LexicalGlueSource.exterior ctx.source guard).face) =
      (forgetFace (LexicalGlueSource.exterior ctx.target (guard.subst ctx.written.dimension)).face).thenMap ctx.geometry.map :=
  ctx.geometry.underFaceOf_project (ctx.geometry.face guard)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical.SubstitutionContext

namespace NatCubical.Glue.Sections.FormationCompiler.Comparison

open ScheduledRussellProducts (Small)

/-- Compare the two actual restrictions by factoring the original
Cartesian map through the old site of a commuting square. -/
def restrictSquare {old new oldSite newSite : Presheaf.{0}}
    {first : Small old} {next : Small new} {change : Map new old}
    (comparison : Comparison next first change)
    (firstSite : Map oldSite old) (nextSite : Map newSite new) (between : Map newSite oldSite)
    (commutes : nextSite.thenMap change = between.thenMap firstSite) :
    Comparison (next.reindex nextSite) (first.reindex firstSite) between :=
  Comparison.factor firstSite between (commutes ▸ comparison.reindexSource nextSite)

private theorem relabelTotal {old new : Presheaf.{0}} {first : Small old} {next : Small new}
    {left right : Map new old} (equal : left = right) (comparison : Comparison next first left) :
    (equal ▸ comparison : Comparison next first right).map.value = comparison.map.value := by
  subst right
  rfl

theorem restrictSquare_projects {old new oldSite newSite : Presheaf.{0}}
    {first : Small old} {next : Small new} {change : Map new old}
    (comparison : Comparison next first change)
    (firstSite : Map oldSite old) (nextSite : Map newSite new) (between : Map newSite oldSite)
    (commutes : nextSite.thenMap change = between.thenMap firstSite)
    {d : Nat} (value : (next.reindex nextSite).family.total.At d) :
    (first.family.reindexFamilyMap firstSite).value.apply
      ((comparison.restrictSquare firstSite nextSite between commutes).map.value.apply value) =
    comparison.map.value.apply ((next.family.reindexFamilyMap nextSite).value.apply value) := by
  let direct : Comparison (next.reindex nextSite) first (between.thenMap firstSite) :=
    commutes ▸ comparison.reindexSource nextSite
  exact ((first.family.reindexLift firstSite).lift_value _ _ (direct.map.over value)).trans
    (congrArg (fun map : Map _ _ => map.apply value) (relabelTotal commutes (comparison.reindexSource nextSite)))

end NatCubical.Glue.Sections.FormationCompiler.Comparison

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open BoundSides (Dimension)
open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison)
open Lexical (SubstitutionContext)

section Raw

variable (ctx : SubstitutionContext) (guard : Dimension ctx.source.dimensionCount)
variable (first : LexicalGlueSource.Reading ctx.source guard)
variable (next : LexicalGlueSource.Reading ctx.target (guard.subst ctx.written.dimension))
variable (baseCmp : Comparison next.base.expected.type first.base.expected.type ctx.geometry.map)
variable (partCmp : Comparison next.part.expected.type first.part.expected.type (ctx.directGlueFace guard).geometry.map)

/-- The square for the two forward maps evaluated from the actual
checked dependent functions, expressed on the ambient base family. -/
def GlueForwardSquare : Prop :=
  ∀ {d : Nat} (value : next.part.expected.type.family.total.At d),
    baseCmp.map.value.apply (next.formation.input.forward.apply value) =
      first.formation.input.forward.apply (partCmp.map.value.apply value)

/-- Assemble the raw comparison from the actual base, part and
forward function. No normalized Glue comparison is assumed. -/
def glueRawComparison (forward : GlueForwardSquare ctx guard first next baseCmp partCmp) :
    Data.GlueComparison next.formation.input.glueData first.formation.input.glueData ctx.geometry.map where
  face parameter := by
    change (LexicalGlueSource.exterior ctx.target (guard.subst ctx.written.dimension)).face.holds parameter ↔
      (LexicalGlueSource.exterior ctx.source guard).face.holds (ctx.geometry.map.apply parameter)
    rw [show (LexicalGlueSource.exterior ctx.target (guard.subst ctx.written.dimension)).face =
      (LexicalGlueSource.exterior ctx.source guard).face.pull ctx.geometry.map from ctx.geometry.face guard]
    rfl
  base := baseCmp.map
  part := ⟨partCmp.map.value, fun value => congrArg Subtype.val (partCmp.map.over value)⟩
  forward := forward

private def gluePartLift (forward : GlueForwardSquare ctx guard first next baseCmp partCmp) :
    (glueRawComparison ctx guard first next baseCmp partCmp forward).part.Lift where
  lift parameter member over :=
    let active := ((glueRawComparison ctx guard first next baseCmp partCmp forward).face parameter).mpr
      (over ▸ member.1.property)
    partCmp.lift.lift ⟨parameter, active⟩ member (Subtype.ext over)
  lift_parameter _ _ _ := congrArg Subtype.val (partCmp.lift.lift_parameter _ _ _)
  lift_value _ _ _ := partCmp.lift.lift_value _ _ _
  ext sites values := partCmp.lift.ext (Subtype.ext sites) values

/-- The original displayed extension has a canonical transport over
the actual checked base and part comparisons. -/
def glueTransportedExtension (forward : GlueForwardSquare ctx guard first next baseCmp partCmp) :
    Data.FibreExtension (data := next.formation.input.glueData) (cof := Cofibrations.original) :=
  (glueRawComparison ctx guard first next baseCmp partCmp forward).liftExtension baseCmp.lift
    (gluePartLift ctx guard first next baseCmp partCmp forward) first.formation.extension

theorem glueTransportedExtension_preserves (forward : GlueForwardSquare ctx guard first next baseCmp partCmp) :
    (glueRawComparison ctx guard first next baseCmp partCmp forward).PreservesFibreExtension
      (glueTransportedExtension ctx guard first next baseCmp partCmp forward) first.formation.extension :=
  (glueRawComparison ctx guard first next baseCmp partCmp forward).liftExtension_preserves baseCmp.lift
    (gluePartLift ctx guard first next baseCmp partCmp forward) first.formation.extension

/-- A chosen target extension is exactly the canonical transported
operation if and only if it preserves the supplied source operation.
Both directions concern complete extension data, including paths. -/
theorem glueExtension_preserves_iff (forward : GlueForwardSquare ctx guard first next baseCmp partCmp) :
    (glueRawComparison ctx guard first next baseCmp partCmp forward).PreservesFibreExtension
        next.formation.extension first.formation.extension ↔
      next.formation.extension = glueTransportedExtension ctx guard first next baseCmp partCmp forward := by
  constructor
  · intro keeps
    exact (glueRawComparison ctx guard first next baseCmp partCmp forward).extension_unique baseCmp.lift
      (gluePartLift ctx guard first next baseCmp partCmp forward) first.formation.extension keeps
      (glueTransportedExtension_preserves ctx guard first next baseCmp partCmp forward)
  · intro same
    rw [same]
    exact glueTransportedExtension_preserves ctx guard first next baseCmp partCmp forward

private abbrev rawKan {context : Presheaf.{0}} (formed : DependentGlue.Formation context) :=
  formed.input.glueData.cchmGlueKan formed.input.base.kan formed.input.part.kan
    formed.input.test formed.input.presented formed.extension

private def reversedNormalizedPresentation {context : Presheaf.{0}} (input : DisplayedGlueInput.{0} context) :
    FamilyMap.Presentation input.normalizedGlueFamily.projection input.glueData.contextMap :=
  { encode := input.normalizedPresentation.decode
    decode := input.normalizedPresentation.encode
    encode_decode := input.normalizedPresentation.decode_encode
    decode_encode := input.normalizedPresentation.encode_decode }

/-- The normalized family is Cartesian over the mixed map. Its Kan
rule is transported using the preservation of the actual base and part
Kan choices and of both components of the chosen fibre extension. -/
def compareGlue (forward : GlueForwardSquare ctx guard first next baseCmp partCmp)
    (keeps : (glueRawComparison ctx guard first next baseCmp partCmp forward).PreservesFibreExtension
      next.formation.extension first.formation.extension) :
    Comparison next.asType.expected.type first.asType.expected.type ctx.geometry.map := by
  let raw := glueRawComparison ctx guard first next baseCmp partCmp forward
  let before := first.formation.input
  let current := next.formation.input
  refine ⟨DisplayedGlueInput.normalizedComparison raw, ?_, ?_⟩
  · exact (current.normalizedPresentation.exactLift.thenLift
      (raw.familyLift baseCmp.lift (gluePartLift ctx guard first next baseCmp partCmp forward))).thenLift
      (reversedNormalizedPresentation before).exactLift
  · intro d box allowed
    have preserves : raw.familyMap.Preserves (rawKan next.formation) (rawKan first.formation) :=
      raw.cchmGlueKan_preserves current.base.kan before.base.kan current.part.kan before.part.kan
        baseCmp.preserves partCmp.preserves current.test before.test current.presented before.presented
        next.formation.extension first.formation.extension keeps
    exact FamilyMap.Preserves.thenFamily
      (FamilyMap.Preserves.thenFamily (current.normalizedPresentation.encode_preserves (rawKan next.formation))
        preserves) (before.normalizedPresentation.decode_preserves (rawKan first.formation)) box allowed

theorem compareGlue_map (forward : GlueForwardSquare ctx guard first next baseCmp partCmp)
    (keeps : (glueRawComparison ctx guard first next baseCmp partCmp forward).PreservesFibreExtension
      next.formation.extension first.formation.extension) :
    (compareGlue ctx guard first next baseCmp partCmp forward keeps).map =
      DisplayedGlueInput.normalizedComparison (glueRawComparison ctx guard first next baseCmp partCmp forward) :=
  rfl

/-- On ungluing a compared value, one obtains the image of its
original base coordinate in the checked base comparison. -/
theorem compareGlue_projectsBase (forward : GlueForwardSquare ctx guard first next baseCmp partCmp)
    (keeps : (glueRawComparison ctx guard first next baseCmp partCmp forward).PreservesFibreExtension
      next.formation.extension first.formation.extension) :
    (compareGlue ctx guard first next baseCmp partCmp forward keeps).map.value.thenMap
        (first.formation.input.normalizedGlueEncode.thenMap first.formation.input.glueData.unglue) =
      (next.formation.input.normalizedGlueEncode.thenMap next.formation.input.glueData.unglue).thenMap
        baseCmp.map.value := by
  apply Map.equal_of_apply_eq
  intro d value
  let raw := glueRawComparison ctx guard first next baseCmp partCmp forward
  let named := raw.familyMap.value.apply (next.formation.input.normalizedGlueEncode.apply value)
  change first.formation.input.glueData.unglue.apply (first.formation.input.normalizedGlueEncode.apply
    (first.formation.input.normalizedGlueDecode.apply named)) = _
  rw [first.formation.input.normalizedGlueEncode_decode named]
  rfl

end Raw

section ForwardComparison

variable (ctx : SubstitutionContext) (guard : Dimension ctx.source.dimensionCount)

private abbrev firstSite := forgetFace (LexicalGlueSource.exterior ctx.source guard).face
private abbrev nextSite := forgetFace (LexicalGlueSource.exterior ctx.target (guard.subst ctx.written.dimension)).face
private abbrev faceMap := (ctx.directGlueFace guard).geometry.map

variable (firstBase : ExpectedType ctx.old) (nextBase : ExpectedType ctx.new)
variable (firstPart : ExpectedType (ctx.directGlueFace guard).old) (nextPart : ExpectedType (ctx.directGlueFace guard).new)
variable (baseCmp : Comparison nextBase.type firstBase.type ctx.geometry.map)
variable (partCmp : Comparison nextPart.type firstPart.type (faceMap ctx guard))

private def glueRestrictedBaseComparison :
    Comparison (nextBase.type.reindex (nextSite ctx guard)) (firstBase.type.reindex (firstSite ctx guard))
      (faceMap ctx guard) :=
  baseCmp.restrictSquare (firstSite ctx guard) (nextSite ctx guard) (faceMap ctx guard)
    (ctx.directGlueFace_projects guard).symm

private theorem gluePartProjection :
    nextPart.type.family.projection.thenMap (faceMap ctx guard) =
      partCmp.map.value.thenMap firstPart.type.family.projection :=
  Map.equal_of_apply_eq fun value => (partCmp.map.over value).symm

private def glueForwardTailComparison :
    Comparison
      ((nextBase.type.reindex (nextSite ctx guard)).reindex nextPart.type.family.projection)
      ((firstBase.type.reindex (firstSite ctx guard)).reindex firstPart.type.family.projection)
      partCmp.map.value :=
  (glueRestrictedBaseComparison ctx guard firstBase nextBase baseCmp).restrictSquare
    firstPart.type.family.projection nextPart.type.family.projection partCmp.map.value
    (gluePartProjection ctx guard firstPart nextPart partCmp)

/-- The forward checking goal is a dependent Pi on the actual
restricted face. Compare its body along the displayed part projection
after restricting the ambient base along the scoped face. -/
def glueForwardComparison :
    Comparison
      (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior ctx.target (guard.subst ctx.written.dimension))
        nextBase nextPart).expected.type
      (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior ctx.source guard) firstBase firstPart).expected.type
      (faceMap ctx guard) :=
  partCmp.pi (glueForwardTailComparison ctx guard firstBase nextBase firstPart nextPart baseCmp partCmp)

private theorem comparedOpenBody {old new : Presheaf.{0}} {change : Map new old}
    {firstDomain : Small old} {nextDomain : Small new}
    {firstBody : Small firstDomain.family.total} {nextBody : Small nextDomain.family.total}
    (domains : Comparison nextDomain firstDomain change) (tails : Comparison nextBody firstBody domains.map.value)
    (first : Section (firstDomain.pi firstBody)) (next : Section (nextDomain.pi nextBody))
    (agrees : Section.Compares (domains.pi tails) first next) :
    Section.Compares tails (openBody first) (openBody next) := by
  intro d value
  let site := nextDomain.family.projection.apply value
  let localFn := next.member.apply site
  let oldFn := first.member.apply (change.apply site)
  let original := domains.map.value.apply value
  have localFits : nextDomain.family.projection.apply value = localFn.1 := (next.indexed site).symm
  have oldFits : firstDomain.family.projection.apply original = oldFn.1 :=
    (domains.map.over value).trans (first.indexed (change.apply site)).symm
  have actualFits : firstDomain.family.projection.apply original = ((domains.pi tails).map.value.apply localFn).1 :=
    (domains.map.over value).trans (congrArg change.apply localFits)
  have nextValue : (openBody next).member.apply value = DependentProduct.evaluate localFn value localFits := rfl
  have firstValue : (openBody first).member.apply original = DependentProduct.evaluate oldFn original oldFits :=
    DependentProduct.evaluate_eq (congrArg first.member.apply (domains.map.over value)) rfl
      (first.indexed (firstDomain.family.projection.apply original)).symm oldFits
  exact (congrArg tails.map.value.apply nextValue).trans
    ((DependentProduct.productMap_evaluate domains.map tails.map domains.lift localFn value localFits actualFits).trans
      ((DependentProduct.evaluate_eq (agrees site) rfl actualFits oldFits).trans firstValue.symm))

variable (firstForward : Section (LexicalGlueSource.forwardGoal
  (LexicalGlueSource.exterior ctx.source guard) firstBase firstPart).expected.type)
variable (nextForward : Section (LexicalGlueSource.forwardGoal
  (LexicalGlueSource.exterior ctx.target (guard.subst ctx.written.dimension)) nextBase nextPart).expected.type)
variable (forwardAgrees : Section.Compares
  (glueForwardComparison ctx guard firstBase nextBase firstPart nextPart baseCmp partCmp) firstForward nextForward)

/-- Form the relative comparison before asking for the target
extension. Both forward maps come from the actual compared sections. -/
def glueLocalComparisonAt :
    Data.GlueComparison (Data.fullFibreData (LexicalGlueSource.forwardMap nextForward))
      (Data.fullFibreData (LexicalGlueSource.forwardMap firstForward)) (faceMap ctx guard) where
  face _ := Iff.rfl
  base := (glueRestrictedBaseComparison ctx guard firstBase nextBase baseCmp).map
  part := partCmp.map
  forward value := by
    let baseOnFace := glueRestrictedBaseComparison ctx guard firstBase nextBase baseCmp
    let last := glueForwardTailComparison ctx guard firstBase nextBase firstPart nextPart baseCmp partCmp
    let firstSite := firstPart.type.family.projection
    let nextSite := nextPart.type.family.projection
    let firstProjection := ((firstBase.type.reindex (Direct.firstSite ctx guard)).family.reindexFamilyMap firstSite).value
    let nextProjection := ((nextBase.type.reindex (Direct.nextSite ctx guard)).family.reindexFamilyMap nextSite).value
    let localValue := (openBody nextForward).member.apply value
    have evaluation : Section.Compares last (openBody firstForward) (openBody nextForward) :=
      comparedOpenBody partCmp last firstForward nextForward forwardAgrees
    change baseOnFace.map.value.apply (nextProjection.apply localValue) =
      firstProjection.apply ((openBody firstForward).member.apply (partCmp.map.value.apply value))
    exact (baseOnFace.restrictSquare_projects firstSite nextSite partCmp.map.value
      (gluePartProjection ctx guard firstPart nextPart partCmp) localValue).symm.trans
      (congrArg firstProjection.apply (evaluation value))

/-- Canonically transport the old face-local extension to the actual
target forward function, before the extension lookup. -/
def transportGlueLocalExtension (extension : Data.FibreExtension
    (data := Data.fullFibreData (LexicalGlueSource.forwardMap firstForward)) (cof := Cofibrations.original)) :
    Data.FibreExtension (data := Data.fullFibreData (LexicalGlueSource.forwardMap nextForward))
      (cof := Cofibrations.original) :=
  (glueLocalComparisonAt ctx guard firstBase nextBase firstPart nextPart baseCmp partCmp firstForward nextForward
    forwardAgrees).liftExtension (glueRestrictedBaseComparison ctx guard firstBase nextBase baseCmp).lift partCmp.lift extension

theorem transportGlueLocalExtension_preserves (extension : Data.FibreExtension
    (data := Data.fullFibreData (LexicalGlueSource.forwardMap firstForward)) (cof := Cofibrations.original)) :
    (glueLocalComparisonAt ctx guard firstBase nextBase firstPart nextPart baseCmp partCmp firstForward nextForward
      forwardAgrees).PreservesFibreExtension
      (transportGlueLocalExtension ctx guard firstBase nextBase firstPart nextPart baseCmp partCmp firstForward nextForward
        forwardAgrees extension) extension :=
  (glueLocalComparisonAt ctx guard firstBase nextBase firstPart nextPart baseCmp partCmp firstForward nextForward
    forwardAgrees).liftExtension_preserves (glueRestrictedBaseComparison ctx guard firstBase nextBase baseCmp).lift
      partCmp.lift extension

end ForwardComparison

/-- Comparing the actual checked functions gives the raw forward
square. Evaluation at a generic part member commutes with comparison,
and the two canonical restrictions project back to the ambient base. -/
theorem GlueForwardSquare.ofChecked (ctx : SubstitutionContext) (guard : Dimension ctx.source.dimensionCount)
    (first : LexicalGlueSource.Reading ctx.source guard)
    (next : LexicalGlueSource.Reading ctx.target (guard.subst ctx.written.dimension))
    (baseCmp : Comparison next.base.expected.type first.base.expected.type ctx.geometry.map)
    (partCmp : Comparison next.part.expected.type first.part.expected.type (ctx.directGlueFace guard).geometry.map)
    (agrees : Section.Compares
      (glueForwardComparison ctx guard first.base.expected next.base.expected first.part.expected next.part.expected
        baseCmp partCmp) first.forward.member next.forward.member) :
    GlueForwardSquare ctx guard first next baseCmp partCmp := by
  intro d value
  let baseOnFace := glueRestrictedBaseComparison ctx guard first.base.expected next.base.expected baseCmp
  let last := glueForwardTailComparison ctx guard first.base.expected next.base.expected first.part.expected
    next.part.expected baseCmp partCmp
  let fromNextFace := (next.base.expected.type.family.reindexFamilyMap (nextSite ctx guard)).value
  let fromFirstFace := (first.base.expected.type.family.reindexFamilyMap (firstSite ctx guard)).value
  let fromNextPart := ((next.base.expected.type.reindex (nextSite ctx guard)).family.reindexFamilyMap
    next.part.expected.type.family.projection).value
  let fromFirstPart := ((first.base.expected.type.reindex (firstSite ctx guard)).family.reindexFamilyMap
    first.part.expected.type.family.projection).value
  let localValue := (openBody next.forward.member).member.apply value
  have evaluation : Section.Compares last (openBody first.forward.member) (openBody next.forward.member) :=
    comparedOpenBody partCmp last first.forward.member next.forward.member agrees
  change baseCmp.map.value.apply (fromNextFace.apply (fromNextPart.apply localValue)) =
    fromFirstFace.apply (fromFirstPart.apply ((openBody first.forward.member).member.apply (partCmp.map.value.apply value)))
  calc
    _ = fromFirstFace.apply (baseOnFace.map.value.apply (fromNextPart.apply localValue)) :=
      (baseCmp.restrictSquare_projects (firstSite ctx guard) (nextSite ctx guard) (faceMap ctx guard)
        (ctx.directGlueFace_projects guard).symm (fromNextPart.apply localValue)).symm
    _ = fromFirstFace.apply (fromFirstPart.apply (last.map.value.apply localValue)) :=
      congrArg fromFirstFace.apply
        ((baseOnFace.restrictSquare_projects first.part.expected.type.family.projection
          next.part.expected.type.family.projection partCmp.map.value
          (gluePartProjection ctx guard first.part.expected next.part.expected partCmp) localValue).symm)
    _ = _ := congrArg (fun member => fromFirstFace.apply (fromFirstPart.apply member)) (evaluation value)

section LocalExtension

variable (ctx : SubstitutionContext) (guard : Dimension ctx.source.dimensionCount)
variable (first : LexicalGlueSource.Reading ctx.source guard)
variable (next : LexicalGlueSource.Reading ctx.target (guard.subst ctx.written.dimension))
variable (baseCmp : Comparison next.base.expected.type first.base.expected.type ctx.geometry.map)
variable (partCmp : Comparison next.part.expected.type first.part.expected.type (faceMap ctx guard))

private theorem faceProjection_injective {context : Presheaf.{0}} (face : Face context) (base : Small context)
    {d : Nat} {left right : (base.reindex (forgetFace face)).family.total.At d}
    (projects : (base.family.reindexFamilyMap (forgetFace face)).value.apply left =
      (base.family.reindexFamilyMap (forgetFace face)).value.apply right) : left = right :=
  (base.family.reindexLift (forgetFace face)).ext (Subtype.ext (congrArg Sigma.fst projects)) projects

/-- The same forward square compares the chosen fibre operations in
the two face-local contexts where the extensions were supplied. -/
def glueLocalComparison (forward : GlueForwardSquare ctx guard first next baseCmp partCmp) :
    Data.GlueComparison (Data.fullFibreData next.data.equivalence.forward)
      (Data.fullFibreData first.data.equivalence.forward) (faceMap ctx guard) where
  face _ := Iff.rfl
  base := (glueRestrictedBaseComparison ctx guard first.base.expected next.base.expected baseCmp).map
  part := partCmp.map
  forward member := by
    apply faceProjection_injective (LexicalGlueSource.exterior ctx.source guard).face first.base.expected.type
    exact (baseCmp.restrictSquare_projects (firstSite ctx guard) (nextSite ctx guard) (faceMap ctx guard)
      (ctx.directGlueFace_projects guard).symm (next.data.equivalence.forward.value.apply member)).trans (forward member)

private def valueOnFace {context : Presheaf.{0}} (data : LexicalGlueType context)
    {d : Nat} (base : data.base.type.family.total.At d) (active : data.guard.face.holds base.1) :
    (data.base.type.reindex (forgetFace data.guard.face)).family.total.At d :=
  ⟨⟨base.1, active⟩, base.2⟩

private theorem extension_faceView {context : Presheaf.{0}} (data : LexicalGlueType context)
    {d : Nat} {base : data.base.type.family.total.At d} {extent : Extent d}
    (active : data.guard.face.holds base.1) (allowed : Cofibrations.original.allows extent)
    (boundary : Data.FibreBoundary (data := data.displayed.glueData) base extent) :
    ∃ localBoundary : Data.FibreBoundary (data := Data.fullFibreData data.equivalence.forward)
        (valueOnFace data base active) extent,
      let localPoint := data.equivalence.fibreExtension.extend (valueOnFace data base active) extent True.intro
        allowed localBoundary
      let displayedPoint := data.extension.extend base extent active allowed boundary
      displayedPoint.piece = localPoint.piece ∧
        displayedPoint.path = (data.base.type.family.reindexFamilyMap (forgetFace data.guard.face)).value.apply localPoint.path ∧
        (∀ {e : Nat} (probe : BoundSides.CubeSub d e) (exposed : extent.holds probe),
          localBoundary.piece.value probe exposed = boundary.piece.value probe exposed) ∧
        (∀ {e : Nat} (probe : BoundSides.CubeSub d e) (exposed : extent.holds probe),
          (data.base.type.family.reindexFamilyMap (forgetFace data.guard.face)).value.apply
            (localBoundary.path.value probe exposed) = boundary.path.value probe exposed) := by
  exact ⟨_, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Preservation by the checked face-local extensions implies
preservation by their displayed projections. The entire boundary is
compared on the face, including every path coordinate. -/
theorem glueExtension_fromLocal (forward : GlueForwardSquare ctx guard first next baseCmp partCmp)
    (localKeeps : (glueLocalComparison ctx guard first next baseCmp partCmp forward).PreservesFibreExtension
      next.extension first.extension) :
    (glueRawComparison ctx guard first next baseCmp partCmp forward).PreservesFibreExtension
      next.formation.extension first.formation.extension := by
  let raw := glueRawComparison ctx guard first next baseCmp partCmp forward
  let localCmp := glueLocalComparison ctx guard first next baseCmp partCmp forward
  let firstProjection := (first.base.expected.type.family.reindexFamilyMap (firstSite ctx guard)).value
  let nextProjection := (next.base.expected.type.family.reindexFamilyMap (nextSite ctx guard)).value
  have projects : ∀ {d : Nat} (value : (next.base.expected.type.reindex (nextSite ctx guard)).family.total.At d),
      firstProjection.apply (localCmp.base.value.apply value) =
        baseCmp.map.value.apply (nextProjection.apply value) :=
    baseCmp.restrictSquare_projects (firstSite ctx guard) (nextSite ctx guard) (faceMap ctx guard)
      (ctx.directGlueFace_projects guard).symm
  intro d base extent active movedActive allowed boundary
  let nextRoot := valueOnFace next.data base active
  let firstRoot := valueOnFace first.data (raw.base.value.apply base) movedActive
  obtain ⟨nextBoundary, nextPiece, nextPath, nextPieces, nextPaths⟩ :=
    extension_faceView next.data active allowed boundary
  obtain ⟨firstBoundary, firstPiece, firstPath, firstPieces, firstPaths⟩ :=
    extension_faceView first.data movedActive allowed (raw.mapFibreBoundary boundary)
  have roots : localCmp.base.value.apply nextRoot = firstRoot :=
    faceProjection_injective (LexicalGlueSource.exterior ctx.source guard).face first.base.expected.type (projects nextRoot)
  have boundaries : HEq (localCmp.mapFibreBoundary nextBoundary) firstBoundary := by
    apply Data.FibreBoundary.heq_fields roots rfl
    · intro e probe before after
      exact (congrArg partCmp.map.value.apply (nextPieces probe before)).trans (firstPieces probe after).symm
    · intro e probe before after
      apply faceProjection_injective (LexicalGlueSource.exterior ctx.source guard).face first.base.expected.type
      exact (projects (nextBoundary.path.value probe before)).trans
        ((congrArg baseCmp.map.value.apply (nextPaths probe before)).trans (firstPaths probe after).symm)
  have localResult := localKeeps nextRoot extent True.intro True.intro allowed nextBoundary
  have localPiece := first.extension.piece_congr roots rfl boundaries True.intro True.intro allowed allowed
  have localPath := first.extension.path_congr roots rfl boundaries True.intro True.intro allowed allowed
  apply Prod.ext
  · exact (congrArg partCmp.map.value.apply nextPiece).trans
      ((congrArg Prod.fst localResult).trans (localPiece.trans firstPiece.symm))
  · exact (congrArg baseCmp.map.value.apply nextPath).trans
      ((projects (next.extension.extend nextRoot extent True.intro allowed nextBoundary).path).symm.trans
        ((congrArg firstProjection.apply ((congrArg Prod.snd localResult).trans localPath)).trans firstPath.symm))

/-- The local comparison computed from checked forward sections
agrees with the restriction of the displayed Glue comparison. -/
theorem glueLocalComparison_checked (forward : GlueForwardSquare ctx guard first next baseCmp partCmp)
    (agrees : Section.Compares
      (glueForwardComparison ctx guard first.base.expected next.base.expected first.part.expected next.part.expected
        baseCmp partCmp) first.forward.member next.forward.member) :
    glueLocalComparison ctx guard first next baseCmp partCmp forward =
      glueLocalComparisonAt ctx guard first.base.expected next.base.expected first.part.expected next.part.expected
        baseCmp partCmp first.forward.member next.forward.member agrees :=
  Data.GlueComparison.ext_components rfl rfl

/-- A host offering the canonically transported local extension
automatically supplies the compatibility required by the full
displayed comparison. -/
theorem glueExtension_fromCanonical (forward : GlueForwardSquare ctx guard first next baseCmp partCmp)
    (agrees : Section.Compares
      (glueForwardComparison ctx guard first.base.expected next.base.expected first.part.expected next.part.expected
        baseCmp partCmp) first.forward.member next.forward.member)
    (offered : next.extension = transportGlueLocalExtension ctx guard first.base.expected next.base.expected
      first.part.expected next.part.expected baseCmp partCmp first.forward.member next.forward.member agrees first.extension) :
    (glueRawComparison ctx guard first next baseCmp partCmp forward).PreservesFibreExtension
      next.formation.extension first.formation.extension := by
  apply glueExtension_fromLocal ctx guard first next baseCmp partCmp forward
  rw [glueLocalComparison_checked ctx guard first next baseCmp partCmp forward agrees, offered]
  exact transportGlueLocalExtension_preserves ctx guard first.base.expected next.base.expected first.part.expected
    next.part.expected baseCmp partCmp first.forward.member next.forward.member agrees first.extension

end LocalExtension

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct
