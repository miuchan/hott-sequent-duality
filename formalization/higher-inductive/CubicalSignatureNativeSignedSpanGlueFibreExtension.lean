import CubicalSignatureNativeDisjointGlueFibreExtension
import CubicalSignatureNativeSignedSpanGlueData
import CubicalGlueExtensionPullback
import CubicalGlueSectionFibreExtension

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueFibreExtension

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineClockSpan (intervalDrop)
open SignatureNativeClockEndpoints (readSign readSign_end)
open SignatureNativePrefixCodeLineKanRealignment (signFace signFace_iff)
open SignatureNativeSignedSpanGlueData (face data partProjection ambient forward_value)
open SignatureNativeDisjointGlueFibreExtension (branchData assemble)
open SignatureNativeFixedCodeLineTransport (EndpointSpan)
open SignatureNativeUniverseRoofs (Model Arrow category)

universe u

noncomputable section

variable (A : Context.{u})

def branch (side : Bool) : Face (Cylinder A) := ⟨(signFace A side).Holds, (signFace A side).stable⟩

theorem coverage {d : Nat} {value : (Cylinder A).At d} (active : (face A).holds value) :
    ∃ side, (branch A side).holds value := by
  rcases active with lower | upper
  · exact ⟨false, lower⟩
  · exact ⟨true, upper⟩

theorem disjoint {d : Nat} {value : (Cylinder A).At d} (lower : (branch A false).holds value)
    (upper : (branch A true).holds value) : False :=
  Bool.noConfusion ((readSign_end false).symm.trans
    ((congrArg readSign (((signFace_iff A false value).mp lower).symm.trans
      ((signFace_iff A true value).mp upper))).trans (readSign_end true)))

def drop (side : Bool) : Map (branch A side).context A where
  apply point := point.val.1
  natural _ _ := rfl

private theorem branch_at_end (side : Bool) {d : Nat} (value : A.At d) :
    (branch A side).holds ((endpointMap A side).apply value) :=
  (signFace_iff A side ((endpointMap A side).apply value)).mpr rfl

private theorem at_branch (side : Bool) {d : Nat} (value : (branch A side).context.At d) :
    (endpointMap A side).apply value.val.1 = value.val :=
  Prod.ext rfl ((signFace_iff A side value.val).mp value.property).symm

variable {A} {ends : Bool → Model A} (span : EndpointSpan ends) (sections : ∀ side, Arrow (ends side) span.apex)
  (side : Bool)

abbrev limited := branchData (data ends span sections) (branch A side)

private abbrev dropAmbient := span.apex.family.reindexFamilyMap (intervalDrop A)
private abbrev liftAmbient := span.apex.family.reindexLift (intervalDrop A)
private abbrev full := Data.fullFibreData (sections side)

private def baseMap : FamilyMap (limited span sections side).baseOver (full span sections side).baseOver (drop A side) where
  value := ⟨fun point => (dropAmbient span).value.apply point.val,
    fun point sub => (dropAmbient span).value.natural point.val sub⟩
  over point := (dropAmbient span).over point.val

private theorem sameTag {d : Nat} (point : (limited span sections side).Part.At d) : point.val.1 = side := by
  have same : ((partProjection ends).apply point.val).val.2 = RelativeMapHomotopy.endPosition side :=
    (signFace_iff A side _).mp point.property
  exact (readSign_end point.val.1).symm.trans ((congrArg readSign same).trans (readSign_end side))

private def partValue {d : Nat} (point : (limited span sections side).Part.At d) : (ends side).family.total.At d :=
  cast (congrArg (fun sign => (ends sign).family.total.At d) (sameTag span sections side point)) point.val.2

private theorem part_natural {d e : Nat} (point : (limited span sections side).Part.At d) (sub : CubeSub d e) :
    (ends side).family.total.restrict (partValue span sections side point) sub =
      partValue span sections side ((limited span sections side).Part.restrict point sub) := by
  obtain ⟨⟨tag, value⟩, visible⟩ := point
  have reads : tag = side := sameTag span sections side ⟨⟨tag, value⟩, visible⟩
  subst tag
  rfl

private theorem part_over {d : Nat} (point : (limited span sections side).Part.At d) :
    (ends side).family.projection.apply (partValue span sections side point) =
      (drop A side).apply ((limited span sections side).partOver.apply point) := by
  obtain ⟨⟨tag, value⟩, visible⟩ := point
  have reads : tag = side := sameTag span sections side ⟨⟨tag, value⟩, visible⟩
  subst tag
  rfl

private def partMap : FamilyMap (limited span sections side).partOver (full span sections side).partOver (drop A side) where
  value := ⟨partValue span sections side, part_natural span sections side⟩
  over := part_over span sections side

private theorem forward_reads {d : Nat} (point : (limited span sections side).Part.At d) :
    (baseMap span sections side).value.apply ((limited span sections side).forward.apply point) =
      (sections side).value.apply ((partMap span sections side).value.apply point) := by
  obtain ⟨⟨tag, value⟩, visible⟩ := point
  have reads : tag = side := sameTag span sections side ⟨⟨tag, value⟩, visible⟩
  subst tag
  exact forward_value ends span sections ⟨side, value⟩

/-- Each actual signed branch is the original full-fibre datum of the
    section of that endpoint leg, in its own parameter chart. -/
def comparison : Data.GlueComparison (limited span sections side) (full span sections side) (drop A side) where
  face _ := Iff.rfl
  base := baseMap span sections side
  part := partMap span sections side
  forward := forward_reads span sections side

private def baseValue {d : Nat} (parameter : (branch A side).context.At d) (value : span.apex.family.total.At d)
    (fits : span.apex.family.projection.apply value = (drop A side).apply parameter) : (limited span sections side).Base.At d :=
  let point := (liftAmbient span).lift parameter.val value fits
  ⟨point, by
    change (branch A side).holds ((ambient ends span).family.projection.apply point)
    exact ((liftAmbient span).lift_parameter _ _ fits).symm ▸ parameter.property⟩

def baseLift : (comparison span sections side).base.Lift where
  lift := baseValue span sections side
  lift_parameter _ _ fits := Subtype.ext ((liftAmbient span).lift_parameter _ _ fits)
  lift_value _ _ fits := (liftAmbient span).lift_value _ _ fits
  ext same value := Subtype.ext ((liftAmbient span).ext (congrArg Subtype.val same) value)

private def packPart {d : Nat} (value : (ends side).family.total.At d) : (limited span sections side).Part.At d :=
  ⟨⟨side, value⟩, branch_at_end A side value.1⟩

private theorem pack_read {d : Nat} (value : (limited span sections side).Part.At d) :
    packPart span sections side (partValue span sections side value) = value := by
  obtain ⟨⟨tag, value⟩, visible⟩ := value
  have reads : tag = side := sameTag span sections side ⟨⟨tag, value⟩, visible⟩
  subst tag
  rfl

def partLift : (comparison span sections side).part.Lift where
  lift _ value _ := packPart span sections side value
  lift_parameter parameter _ fits := Subtype.ext
    ((congrArg (endpointMap A side).apply fits).trans (at_branch A side parameter))
  lift_value _ _ _ := rfl
  ext _ value := (pack_read span sections side _).symm.trans
    ((congrArg (packPart span sections side) value).trans (pack_read span sections side _))

variable (split : ∀ sign, (sections sign).thenFamily (span.leg sign) = (category A).id (ends sign))

private def sectionExtension : Data.FibreExtension (data := full span sections side) (cof := Cofibrations.original) :=
  GlueSectionFibreExtension.extension (full span sections side) (span.leg side).value
    (Map.equal_of_apply_eq (span.leg side).over)
    (congrArg FamilyMap.value (split side)) (ends side).kan (Classical.choice (span.cover side))

def branchExtension : Data.FibreExtension (data := limited span sections side) (cof := Cofibrations.original) :=
  (comparison span sections side).liftExtension (baseLift span sections side) (partLift span sections side)
    (sectionExtension span sections side split)

/-- The two sections of the actual marked endpoint span give a single
    natural fibre extension for the whole CCHM Glue face. -/
def extension : Data.FibreExtension (data := data ends span sections) (cof := Cofibrations.original) :=
  assemble (data ends span sections) (branch A) (coverage A) (disjoint A) (fun sign => branchExtension span sections sign split)

end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueFibreExtension
