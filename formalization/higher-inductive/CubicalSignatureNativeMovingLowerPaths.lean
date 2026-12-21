import CubicalSignatureNativeLinePathSpans
import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativeMovingLowerPaths

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Arrow Model)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths endpoint relativeLower relativeLowerUniform)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan pullbackKan)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {S K : Context.{u}} (line : NaturalTypeLine S K) (family : Model K)
  (cap : Map S (line.endType family false).family.total)

private abbrev span := SignatureNativeLinePathSpans.displayed line family
private abbrev lower := SignatureNativeLinePathSpans.atEnd line family false

private def Fits {d : Nat} (site : S.At d) (member : (span line family).fibre site) : Prop :=
  (lower line family).value.apply ⟨site, member⟩ = cap.apply site

private theorem fits_restrict {d e : Nat} {site : S.At d} {member : (span line family).fibre site}
    (fits : Fits line family cap site member) (sub : CubeSub d e) :
    Fits line family cap (S.restrict site sub) ((span line family).restrict member sub) :=
  ((lower line family).value.natural ⟨site, member⟩ sub).symm.trans
    ((congrArg (fun name => (line.endType family false).family.total.restrict name sub) fits).trans
      (cap.natural site sub))

private theorem subtype_heq {P : Type (u+1)} {F : P → Type u} {G : ∀ p : P, F p → Prop}
    {p q : P} {a : Subtype (G p)} {b : Subtype (G q)}
    (bases : p = q) (values : HEq a.val b.val) : HEq a b := by
  cases bases
  exact heq_of_eq (Subtype.ext (eq_of_heq values))

/-- The small fibre of lifts of the whole moving line, with its prescribed lower read. -/
def displayed : Displayed.{u+1,u} S where
  fibre site := {member : (span line family).fibre site // Fits line family cap site member}
  restrict value sub := ⟨(span line family).restrict value.val sub, fits_restrict line family cap value.property sub⟩
  identity value := subtype_heq (F := (span line family).fibre) (G := Fits line family cap) (S.identity _)
    ((span line family).identity value.val)
  compose value first next := subtype_heq (F := (span line family).fibre) (G := Fits line family cap) (S.compose _ first next)
    ((span line family).compose value.val first next)
  congruent := by
    intro d e site value first next same
    exact subtype_heq (F := (span line family).fibre) (G := Fits line family cap) (S.congruent site same)
      ((span line family).congruent value.val same)

def forget : Map (displayed line family cap).total (span line family).total :=
  ⟨fun value => ⟨value.1, (show {member // Fits line family cap value.1 member} from value.2).val⟩, fun _ _ => rfl⟩

def trajectory : Map (displayed line family cap).total (paths family.family.total) :=
  (forget line family cap).thenMap (SignatureNativeLinePathSpans.trajectory line family)

theorem lower_exact {d : Nat} (value : (displayed line family cap).total.At d) :
    (lower line family).value.apply ((forget line family cap).apply value) = cap.apply value.1 :=
  (show {member // Fits line family cap value.1 member} from value.2).property

theorem lower_reads {d : Nat} (value : (displayed line family cap).total.At d) :
    (endpoint family.family.total false).apply ((trajectory line family cap).apply value) =
      (line.endInclude family false).value.apply (cap.apply value.1) :=
  (SignatureNativeLinePathSpans.atEnd_value line family false ((forget line family cap).apply value)).symm.trans
    (congrArg (line.endInclude family false).value.apply (lower_exact line family cap value))

theorem ext {d : Nat} {left right : (displayed line family cap).total.At d}
    (base : left.1 = right.1) (whole : (trajectory line family cap).apply left = (trajectory line family cap).apply right) :
    left = right := by
  have same := SignatureNativeLinePathSpans.ext line family (first := (forget line family cap).apply left)
    (next := (forget line family cap).apply right) base whole
  exact Sigma.ext base (subtype_heq (F := (span line family).fibre) (G := Fits line family cap)
    base (Sigma.ext_iff.mp same).2)

variable (capAt : cap.thenMap (line.endType family false).family.projection = Map.identityMap S)

include capAt in
private theorem cap_over {d : Nat} (site : S.At d) :
    (line.endType family false).family.projection.apply (cap.apply site) = site :=
  congrArg (fun name : Map S S => name.apply site) capAt

/-- Name a whole lift using its actual base line and its actual lower endpoint. -/
def name {d : Nat} (site : S.At d) (whole : family.family.total.At (d+1))
    (over : whole.1 = line.line site)
    (fits : (endpoint family.family.total false).apply whole = (line.endInclude family false).value.apply (cap.apply site)) :
    (displayed line family cap).total.At d := by
  let named := SignatureNativeLinePathSpans.name line family site whole over
  have atCap : Fits line family cap site named.2 := by
    apply (line.endLift family false).ext
    · exact ((lower line family).over named).trans (cap_over line family cap capAt site).symm
    · exact (SignatureNativeLinePathSpans.atEnd_value line family false named).trans
        ((congrArg (endpoint family.family.total false).apply
          (SignatureNativeLinePathSpans.trajectory_name line family site whole over)).trans fits)
  exact ⟨site, ⟨named.2, atCap⟩⟩

theorem trajectory_name {d : Nat} (site : S.At d) (whole : family.family.total.At (d+1))
    (over : whole.1 = line.line site)
    (fits : (endpoint family.family.total false).apply whole = (line.endInclude family false).value.apply (cap.apply site)) :
    (trajectory line family cap).apply (name line family cap capAt site whole over fits) = whole :=
  SignatureNativeLinePathSpans.trajectory_name line family site whole over

section NameMaps

variable {P : Context.{u}} (chart : Map P S) (whole : Map P (paths family.family.total))
  (over : ∀ {d} (probe : P.At d), (whole.apply probe).1 = line.line (chart.apply probe))
  (fits : ∀ {d} (probe : P.At d), (endpoint family.family.total false).apply (whole.apply probe) =
    (line.endInclude family false).value.apply (cap.apply (chart.apply probe)))

/-- Natural naming retains the literal whole lift at every generalized probe. -/
def nameMap : FamilyMap (Map.identityMap P) (displayed line family cap).projection chart where
  value := {
    apply probe := name line family cap capAt (chart.apply probe) (whole.apply probe) (over probe) (fits probe)
    natural probe sub := by
      apply ext line family cap
      · exact chart.natural probe sub
      exact ((trajectory line family cap).natural _ sub).symm.trans
        ((congrArg (fun cube => (paths family.family.total).restrict cube sub)
          (trajectory_name line family cap capAt _ _ (over probe) (fits probe))).trans
            ((whole.natural probe sub).trans
              (trajectory_name line family cap capAt _ _ (over (P.restrict probe sub)) (fits (P.restrict probe sub))).symm)) }
  over _ := rfl

theorem nameMap_trajectory {d : Nat} (probe : P.At d) :
    (trajectory line family cap).apply ((nameMap line family cap capAt chart whole over fits).value.apply probe) =
      whole.apply probe :=
  trajectory_name line family cap capAt _ _ (over probe) (fits probe)

end NameMaps

section LowerUniform

def lowerRequest : Map S ((endpoint K false).pullback family.family.projection) where
  apply site := ⟨((line.endInclude family false).value.apply (cap.apply site), line.line site),
    (((line.endInclude family false).over (cap.apply site)).trans
      (congrArg (line.endMap false).apply (cap_over line family cap capAt site))).symm⟩
  natural site sub := Subtype.ext (Prod.ext
    ((cap.thenMap (line.endInclude family false).value).natural site sub) (line.natural site sub))

abbrev lowerLiteral := (relativeLower family.family.projection).pullback (lowerRequest line family cap capAt)

def lowerPack : Map (displayed line family cap).total (lowerLiteral line family cap capAt) where
  apply value := ⟨(value.1, (trajectory line family cap).apply value), Subtype.ext (Prod.ext
    (lower_reads line family cap value) rfl)⟩
  natural value sub := Subtype.ext (Prod.ext rfl ((trajectory line family cap).natural value sub))

private abbrev lowerBase :=
  (relativeLower family.family.projection).pullbackProjection (lowerRequest line family cap capAt)

private abbrev lowerPath :=
  (relativeLower family.family.projection).pullbackForget (lowerRequest line family cap capAt)

def lowerUnpack : Map (lowerLiteral line family cap capAt) (displayed line family cap).total :=
  (nameMap line family cap capAt (lowerBase line family cap capAt) (lowerPath line family cap capAt)
    (fun point => congrArg (fun value => value.val.2) point.property)
    (fun point => congrArg (fun value => value.val.1) point.property)).value

private theorem lowerUnpack_trajectory {d : Nat} (point : (lowerLiteral line family cap capAt).At d) :
    (trajectory line family cap).apply ((lowerUnpack line family cap capAt).apply point) = point.val.2 :=
  nameMap_trajectory line family cap capAt (lowerBase line family cap capAt) (lowerPath line family cap capAt)
    (fun point => congrArg (fun value => value.val.2) point.property)
    (fun point => congrArg (fun value => value.val.1) point.property) point

theorem lowerUnpack_pack {d : Nat} (point : (displayed line family cap).total.At d) :
    (lowerUnpack line family cap capAt).apply ((lowerPack line family cap capAt).apply point) = point :=
  ext line family cap rfl (lowerUnpack_trajectory line family cap capAt ((lowerPack line family cap capAt).apply point))

theorem lowerPack_unpack {d : Nat} (point : (lowerLiteral line family cap capAt).At d) :
    (lowerPack line family cap capAt).apply ((lowerUnpack line family cap capAt).apply point) = point :=
  Subtype.ext (Prod.ext rfl (lowerUnpack_trajectory line family cap capAt point))

/-- The same relative lower-endpoint lifts fill the small fixed-cap family via its literal pullback. -/
def firstUniform : UniformFillers (over := (displayed line family cap).projection) Cofibrations.original :=
  UniformFillers.retract (larger := lowerBase line family cap capAt) {
    intoDomain := lowerPack line family cap capAt
    backDomain := lowerUnpack line family cap capAt
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := fun _ => rfl
    domainCancel := lowerUnpack_pack line family cap capAt
    baseCancel := fun _ => rfl }
    ((relativeLowerUniform family.family.projection family.kan).pullback (lowerRequest line family cap capAt))

def model : Model S := ⟨displayed line family cap, (firstUniform line family cap capAt).kan⟩

/-- Read the upper endpoint as a member in the actual reindexed upper family. -/
def last : Arrow (model line family cap capAt) (line.endType family true) :=
  ⟨(forget line family cap).thenMap (SignatureNativeLinePathSpans.atEnd line family true).value, fun _ => rfl⟩

theorem last_reads {d : Nat} (point : (model line family cap capAt).family.total.At d) :
    (line.endInclude family true).value.apply ((last line family cap capAt).value.apply point) =
      (endpoint family.family.total true).apply ((trajectory line family cap).apply point) :=
  SignatureNativeLinePathSpans.atEnd_value line family true ((forget line family cap).apply point)

theorem last_name {d : Nat} (site : S.At d) (whole : family.family.total.At (d+1))
    (over : whole.1 = line.line site)
    (fits : (endpoint family.family.total false).apply whole = (line.endInclude family false).value.apply (cap.apply site))
    (upper : (line.endType family true).family.total.At d) (sameBase : upper.1 = site)
    (upperRead : (endpoint family.family.total true).apply whole = (line.endInclude family true).value.apply upper) :
    (last line family cap capAt).value.apply (name line family cap capAt site whole over fits) = upper :=
  (line.endLift family true).ext sameBase.symm
    ((last_reads line family cap capAt (name line family cap capAt site whole over fits)).trans
      ((congrArg (endpoint family.family.total true).apply (trajectory_name line family cap capAt site whole over fits)).trans upperRead))

end LowerUniform

section UpperKan

/-- Keep the complete original line and both signed members in the actual endpoint request. -/
def upperRequest : Map (line.endType family true).family.total (relativeEnds family.family.projection) where
  apply value := ⟨line.line value.1,
    fun side => if side then (line.endInclude family true).value.apply value
      else (line.endInclude family false).value.apply (cap.apply value.1),
    fun side => by
      cases side
      · exact ((lowerRequest line family cap capAt).apply value.1).property.symm
      · exact (line.endInclude family true).over value⟩
  natural value sub := RelativeEnds.ext family.family.projection (line.natural value.1 sub)
    (funext fun side => by
      cases side
      · exact (cap.thenMap (line.endInclude family false).value).natural value.1 sub
      · exact (line.endInclude family true).value.natural value sub)

abbrev upperLiteral := (relativeEndsMap family.family.projection).pullback (upperRequest line family cap capAt)

abbrev upperProjection :=
  (relativeEndsMap family.family.projection).pullbackProjection (upperRequest line family cap capAt)

def upperPack : Map (model line family cap capAt).family.total (upperLiteral line family cap capAt) where
  apply value := ⟨((last line family cap capAt).value.apply value, (trajectory line family cap).apply value),
    RelativeEnds.ext family.family.projection rfl (funext fun side => by
      cases side
      · exact lower_reads line family cap value
      · exact (last_reads line family cap capAt value).symm)⟩
  natural value sub := Subtype.ext (Prod.ext ((last line family cap capAt).value.natural value sub)
    ((trajectory line family cap).natural value sub))

private abbrev upperSite :=
  (upperProjection line family cap capAt).thenMap (line.endType family true).family.projection

private abbrev upperPath :=
  (relativeEndsMap family.family.projection).pullbackForget (upperRequest line family cap capAt)

def upperUnpack : Map (upperLiteral line family cap capAt) (model line family cap capAt).family.total :=
  (nameMap line family cap capAt (upperSite line family cap capAt) (upperPath line family cap capAt)
    (fun {d} point => congrArg (fun value : RelativeEnds family.family.projection d => value.named) point.property)
    (fun {d} point => congrArg (fun value : RelativeEnds family.family.projection d => value.point false) point.property)).value

theorem upperUnpack_trajectory {d : Nat} (point : (upperLiteral line family cap capAt).At d) :
    (trajectory line family cap).apply ((upperUnpack line family cap capAt).apply point) = point.val.2 :=
  nameMap_trajectory line family cap capAt (upperSite line family cap capAt) (upperPath line family cap capAt)
    (fun {d} point => congrArg (fun value : RelativeEnds family.family.projection d => value.named) point.property)
    (fun {d} point => congrArg (fun value : RelativeEnds family.family.projection d => value.point false) point.property) point

theorem upperUnpack_last {d : Nat} (point : (upperLiteral line family cap capAt).At d) :
    (last line family cap capAt).value.apply ((upperUnpack line family cap capAt).apply point) = point.val.1 := by
  apply (line.endLift family true).ext
  · rfl
  exact (last_reads line family cap capAt ((upperUnpack line family cap capAt).apply point)).trans
    ((congrArg (endpoint family.family.total true).apply (upperUnpack_trajectory line family cap capAt point)).trans
      (congrArg (fun value : RelativeEnds family.family.projection d => value.point true) point.property))

/-- The fixed-cap family is the actual pullback of the joint endpoint map over the named upper family. -/
def upperIso : Iso (model line family cap capAt).family.total (upperLiteral line family cap capAt) where
  forward := upperPack line family cap capAt
  backward := upperUnpack line family cap capAt
  backward_forward point := ext line family cap rfl
    (upperUnpack_trajectory line family cap capAt ((upperPack line family cap capAt).apply point))
  forward_backward point := Subtype.ext (Prod.ext (upperUnpack_last line family cap capAt point)
    (upperUnpack_trajectory line family cap capAt point))

def lastKan : Kan Cofibrations.original (last line family cap capAt).value := by
  let iso := upperIso line family cap capAt
  have reads : iso.over (last line family cap capAt).value = upperProjection line family cap capAt :=
    Map.equal_of_apply_eq (upperUnpack_last line family cap capAt)
  exact iso.readKan (last line family cap capAt).value
    (reads.symm ▸ pullbackKan (relativeEndsMap family.family.projection) (upperRequest line family cap capAt)
      (relativeEndsKan family.family.projection family.kan))

end UpperKan

end
end NatCubical.Glue.Sections.SignatureNativeMovingLowerPaths
