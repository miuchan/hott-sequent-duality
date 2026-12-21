import CubicalSignatureNativeSignedTableUniformity
import CubicalSignatureNativePrefixCodeLineContractedRoofs
import CubicalSignatureNativeClockEndpoints
import CubicalSignatureNativeUniverseMappingPaths
import CubicalSignatureNativePrefixMemberIdentityTerminal

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineSignedTables

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeClockEndpoints (endPosition_restrict readSign readSign_end)
open RelativeMapHomotopy (endPosition)
open SignatureNativeUniverseMappingPaths (paired)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open DependentProduct (Section evaluate evaluate_at evaluate_natural evaluate_eq)
open SmallDisplayedProducts (decodeMap encodeMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u v w

noncomputable section

variable (A : Context.{u}) (side : Bool)

private theorem tag_heq {d : Nat} {first next : (Cylinder A).At d} (same : first = next)
    (x : PLift (first.2 = endPosition side)) (y : PLift (next.2 = endPosition side)) : HEq x y := by
  cases same
  exact heq_of_eq (Subsingleton.elim _ _)

/-- The small display of literal signed probes of the full cylinder. -/
def domain : Displayed.{u+1,0} (Cylinder A) where
  fibre point := PLift (point.2 = endPosition side)
  restrict chosen sub := ⟨(congrArg (fun time => (representable 1).restrict time sub) chosen.down).trans
    (endPosition_restrict side sub)⟩
  identity _ := tag_heq A side ((Cylinder A).identity _) _ _
  compose _ first next := tag_heq A side ((Cylinder A).compose _ first next) _ _
  congruent {_ _} _ _ _ _ same := tag_heq A side ((Cylinder A).congruent _ same) _ _

def parameter : Map (domain A side).total A := ⟨fun point => point.1.1, fun _ _ => rfl⟩

def endpointSlot : Map A (domain A side).total where
  apply point := ⟨(endpointMap A side).apply point, ⟨rfl⟩⟩
  natural point sub := Sigma.ext ((endpointMap A side).natural point sub)
    (tag_heq A side ((endpointMap A side).natural point sub) _ _)

private theorem slot_named {d : Nat} (point : (domain A side).total.At d) :
    (endpointSlot A side).apply ((parameter A side).apply point) = point := by
  rcases point with ⟨⟨base, time⟩, ⟨eq⟩⟩
  change time = endPosition side at eq
  subst time
  rfl

private theorem slots_monic {d : Nat} : Function.Injective (@(domain A side).projection.apply d) :=
  fun _ _ same => Sigma.ext same (tag_heq A side same _ _)

variable (F : Fibrant.{u+1,u} A)

abbrev value := F.reindex (parameter A side)
abbrev table := SmallDisplayedProducts.displayed (domain A side) (value A side F).family

def tableUniform (fill : UniformFillers (over := F.family.projection) Cofibrations.original) :
    UniformFillers (over := (table A side F).projection) Cofibrations.original :=
  SignatureNativeSignedTableUniformity.uniform (domain A side) (value A side F).family
    (SignatureNativePrefixCodeLineContractedRoofs.reindexUniform F (parameter A side) fill)

def tableFibrant (fill : UniformFillers (over := F.family.projection) Cofibrations.original) :
    Fibrant.{u+1,u} (Cylinder A) := ⟨table A side F, (tableUniform A side F fill).kan⟩

private abbrev large := DependentProduct.displayed (domain A side).projection (value A side F).family.projection

private abbrev chart := F.family.reindexFamilyMap (parameter A side)
private abbrev lifts := F.family.reindexLift (parameter A side)

private theorem position {d e : Nat} (point : F.family.total.At d) (sub : CubeSub d e)
    (slot : (domain A side).total.At e)
    (named : slot.1 = (Cylinder A).restrict ((endpointMap A side).apply point.1) sub) :
    F.family.projection.apply (F.family.total.restrict point sub) = (parameter A side).apply slot :=
  (congrArg Prod.fst named).symm

private def atSlot {d e : Nat} (point : F.family.total.At d) (sub : CubeSub d e)
    (slot : (domain A side).total.At e)
    (named : slot.1 = (Cylinder A).restrict ((endpointMap A side).apply point.1) sub) :
    (value A side F).family.total.At e :=
  (lifts A side F).lift slot (F.family.total.restrict point sub) (position A side F point sub slot named)

private theorem atSlot_slot {d e : Nat} (point : F.family.total.At d) (sub : CubeSub d e)
    (slot : (domain A side).total.At e) (named : slot.1 = (Cylinder A).restrict ((endpointMap A side).apply point.1) sub) :
    (atSlot A side F point sub slot named).1 = slot :=
  (lifts A side F).lift_parameter slot (F.family.total.restrict point sub) (position A side F point sub slot named)

private theorem atSlot_reads {d e : Nat} (point : F.family.total.At d) (sub : CubeSub d e)
    (slot : (domain A side).total.At e) (named : slot.1 = (Cylinder A).restrict ((endpointMap A side).apply point.1) sub) :
    (chart A side F).value.apply (atSlot A side F point sub slot named) = F.family.total.restrict point sub :=
  (lifts A side F).lift_value _ _ _

private def nameSection {d : Nat} (point : F.family.total.At d) :
    Section (domain A side).projection (value A side F).family.projection ((endpointMap A side).apply point.1) where
  apply := atSlot A side F point
  atArgument := atSlot_slot A side F point
  natural sub slot named next after := by
    apply (lifts A side F).ext
    · exact (congrArg (fun a => (domain A side).total.restrict a next) (atSlot_slot A side F point sub slot named)).trans
        (atSlot_slot A side F point (sub.thenDo next) ((domain A side).total.restrict slot next) after).symm
    · exact (((chart A side F).value.natural (atSlot A side F point sub slot named) next).symm.trans
        (congrArg (fun a => F.family.total.restrict a next) (atSlot_reads A side F point sub slot named))).trans
        ((F.family.total.compose point sub next).trans (atSlot_reads A side F point (sub.thenDo next) _ after).symm)
  congruent {_ sub next} same slot named after := by
    apply (lifts A side F).ext
    · exact (atSlot_slot A side F point sub slot named).trans (atSlot_slot A side F point next slot after).symm
    · exact (atSlot_reads A side F point sub slot named).trans
        ((F.family.total.congruent point same).trans (atSlot_reads A side F point next slot after).symm)

private def nameLarge : Map F.family.total (large A side F).total where
  apply point := ⟨(endpointMap A side).apply point.1, nameSection A side F point⟩
  natural point sub := by
    let same := (endpointMap A side).natural point.1 sub
    refine Sigma.ext same (Section.dependent_ext same ?_)
    intro e next slot named after
    have before : slot.1 = (Cylinder A).restrict ((endpointMap A side).apply point.1) (sub.thenDo next) :=
      named.trans ((Cylinder A).compose ((endpointMap A side).apply point.1) sub next)
    apply (lifts A side F).ext
    · exact (atSlot_slot A side F point (sub.thenDo next) slot before).trans
        (atSlot_slot A side F (F.family.total.restrict point sub) next slot after).symm
    · exact (atSlot_reads A side F point (sub.thenDo next) slot before).trans
        (((F.family.total.compose point sub next).symm).trans
          (atSlot_reads A side F (F.family.total.restrict point sub) next slot after).symm)

def name : Map F.family.total (table A side F).total :=
  (nameLarge A side F).thenMap (decodeMap (domain A side) (value A side F).family)

theorem name_base {d : Nat} (point : F.family.total.At d) :
    ((name A side F).apply point).1 = (endpointMap A side).apply point.1 := rfl

/-- A named endpoint table records the restrictions of the original
    member in every generalized signed slot. -/
theorem name_coordinate {d e : Nat} (point : F.family.total.At d) (sub : CubeSub d e)
    (slot : (domain A side).total.At e)
    (named : slot.1 = (Cylinder A).restrict ((endpointMap A side).apply point.1) sub) :
    (chart A side F).value.apply
      (((encodeMap (domain A side) (value A side F).family).apply ((name A side F).apply point)).2.apply sub slot named) =
        F.family.total.restrict point sub := by
  change (chart A side F).value.apply
    ((SmallDisplayedProducts.Member.encode (SmallDisplayedProducts.Member.decode (nameSection A side F point))).apply sub slot named) = _
  rw [SmallDisplayedProducts.Member.encode_decode]
  exact atSlot_reads A side F point sub slot named

private abbrev reendpoint (whole : Displayed.{u+1,v} (Cylinder A)) := whole.reindex (endpointMap A side)

private abbrev readChart : FamilyMap (reendpoint A side (large A side F)).projection (large A side F).projection
    (endpointMap A side) := (large A side F).reindexFamilyMap (endpointMap A side)

private def valueAtEnd {d : Nat} (point : (reendpoint A side (large A side F)).total.At d) :
    (value A side F).family.total.At d :=
  evaluate ((readChart A side F).value.apply point) ((endpointSlot A side).apply point.1) rfl

private def readLarge : Map (reendpoint A side (large A side F)).total F.family.total where
  apply point := (chart A side F).value.apply (valueAtEnd A side F point)
  natural point sub := by
    refine ((chart A side F).value.natural (valueAtEnd A side F point) sub).trans ?_
    apply congrArg (chart A side F).value.apply
    refine (evaluate_natural ((readChart A side F).value.apply point) ((endpointSlot A side).apply point.1) rfl sub ?_).trans ?_
    · exact (congrArg Sigma.fst ((endpointSlot A side).natural point.1 sub)).trans
        ((endpointMap A side).natural point.1 sub).symm
    · exact evaluate_eq ((readChart A side F).value.natural point sub) ((endpointSlot A side).natural point.1 sub) _ rfl

private theorem readLarge_base {d : Nat} (point : (reendpoint A side (large A side F)).total.At d) :
    ((readLarge A side F).apply point).1 = point.1 :=
  congrArg (parameter A side).apply
    (evaluate_at ((readChart A side F).value.apply point) ((endpointSlot A side).apply point.1) rfl)

private def nameLargeAtEnd : Map F.family.total (reendpoint A side (large A side F)).total :=
  liftMap ((large A side F).reindexLift (endpointMap A side)) F.family.projection (nameLarge A side F) (fun _ => rfl)

private theorem read_namedLarge {d : Nat} (point : F.family.total.At d) :
    (readLarge A side F).apply ((nameLargeAtEnd A side F).apply point) = point := by
  let chart := readChart A side F
  let lifts := (large A side F).reindexLift (endpointMap A side)
  let named := (nameLargeAtEnd A side F).apply point
  have atParameter : named.1 = point.1 := lifts.lift_parameter point.1 ((nameLarge A side F).apply point) rfl
  have atValue : chart.value.apply named = (nameLarge A side F).apply point :=
    lifts.lift_value point.1 ((nameLarge A side F).apply point) rfl
  change (SignatureNativePrefixCodeLineSignedTables.chart A side F).value.apply
    (evaluate (chart.value.apply named) ((endpointSlot A side).apply named.1) rfl) = point
  refine (congrArg (SignatureNativePrefixCodeLineSignedTables.chart A side F).value.apply
    (evaluate_eq atValue (congrArg (endpointSlot A side).apply atParameter) rfl rfl)).trans ?_
  exact (atSlot_reads A side F point CubeSub.identity ((endpointSlot A side).apply point.1)
    ((Cylinder A).identity ((endpointMap A side).apply point.1)).symm).trans (F.family.total.identity point)

private theorem named_readLarge {d : Nat} (point : (reendpoint A side (large A side F)).total.At d) :
    (nameLargeAtEnd A side F).apply ((readLarge A side F).apply point) = point := by
  let selected := valueAtEnd A side F point
  let read := (readLarge A side F).apply point
  let frame := readChart A side F
  let lifts := (large A side F).reindexLift (endpointMap A side)
  have base := readLarge_base A side F point
  apply lifts.ext
  · exact (lifts.lift_parameter read.1 ((nameLarge A side F).apply read) rfl).trans base
  · refine (lifts.lift_value read.1 ((nameLarge A side F).apply read) rfl).trans ?_
    let whole := frame.value.apply point
    let current := (endpointSlot A side).apply point.1
    have named : ((endpointMap A side).apply read.1) = whole.1 := congrArg (endpointMap A side).apply base
    refine Sigma.ext named (Section.dependent_ext named ?_)
    intro e sub slot early late
    let probe := (domain A side).total.restrict current sub
    have pin : probe.1 = (Cylinder A).restrict whole.1 sub := rfl
    have same : probe = slot := slots_monic A side (pin.trans late.symm)
    have evalRestr := evaluate_natural whole current rfl sub pin
    have readRestr := ((chart A side F).value.natural selected sub).symm.trans
      (congrArg (chart A side F).value.apply evalRestr)
    have replaced : evaluate ((large A side F).total.restrict whole sub) probe pin =
        whole.2.apply sub slot late :=
      (evaluate_eq rfl same pin late).trans
        (whole.2.congruent (fun axis valuation =>
          congrArg (fun (cube : CubeSub d e) => (cube axis).erase.eval valuation) (cube_right_identity sub)) slot _ _)
    apply (SignatureNativePrefixCodeLineSignedTables.lifts A side F).ext
    · exact (atSlot_slot A side F read sub slot early).trans (whole.2.atArgument sub slot late).symm
    · exact (atSlot_reads A side F read sub slot early).trans
        (readRestr.trans (congrArg (chart A side F).value.apply replaced))

section Restriction

variable {U : Displayed.{u+1,v} (Cylinder A)} {V : Displayed.{u+1,w} (Cylinder A)}
  (f : FamilyMap U.projection V.projection (Map.identityMap (Cylinder A)))

private def reindexMap : Map (reendpoint A side U).total (reendpoint A side V).total :=
  liftMap (V.reindexLift (endpointMap A side)) (reendpoint A side U).projection
    ((U.reindexFamilyMap (endpointMap A side)).value.thenMap f.value)
    (fun point => f.over ((U.reindexFamilyMap (endpointMap A side)).value.apply point))

private theorem reindexMap_over {d : Nat} (point : (reendpoint A side U).total.At d) :
    ((reindexMap A side f).apply point).1 = point.1 :=
  (V.reindexLift (endpointMap A side)).lift_parameter point.1 _ (f.over ((U.reindexFamilyMap (endpointMap A side)).value.apply point))

private theorem reindexMap_reads {d : Nat} (point : (reendpoint A side U).total.At d) :
    (V.reindexFamilyMap (endpointMap A side)).value.apply ((reindexMap A side f).apply point) =
      f.value.apply ((U.reindexFamilyMap (endpointMap A side)).value.apply point) :=
  (V.reindexLift (endpointMap A side)).lift_value point.1 _ (f.over ((U.reindexFamilyMap (endpointMap A side)).value.apply point))

variable (g : FamilyMap V.projection U.projection (Map.identityMap (Cylinder A)))

private theorem reindexMap_inverse (cancel : ∀ {d} (point : U.total.At d), g.value.apply (f.value.apply point) = point)
    {d : Nat} (point : (reendpoint A side U).total.At d) :
    (reindexMap A side g).apply ((reindexMap A side f).apply point) = point := by
  apply (U.reindexLift (endpointMap A side)).ext
  · exact (reindexMap_over A side g _).trans (reindexMap_over A side f point)
  · exact (reindexMap_reads A side g _).trans
      ((congrArg g.value.apply (reindexMap_reads A side f point)).trans (cancel _))

end Restriction

private abbrev tablePresentation := SmallDisplayedProducts.presentation (domain A side) (value A side F).family
private abbrev readSmall := reindexMap A side (tablePresentation A side F).encode
private abbrev nameSmall := reindexMap A side (tablePresentation A side F).decode

/-- Evaluation at the identity signed slot identifies the restriction of
    a table with its original endpoint family. -/
def atEndIso : Iso (reendpoint A side (table A side F)).total F.family.total where
  forward := (readSmall A side F).thenMap (readLarge A side F)
  backward := (nameLargeAtEnd A side F).thenMap (nameSmall A side F)
  backward_forward point := by
    change (nameSmall A side F).apply ((nameLargeAtEnd A side F).apply
      ((readLarge A side F).apply ((readSmall A side F).apply point))) = point
    rw [named_readLarge]
    exact reindexMap_inverse A side (tablePresentation A side F).encode (tablePresentation A side F).decode
      (fun point => (tablePresentation A side F).decode_encode point) point
  forward_backward point := by
    change (readLarge A side F).apply ((readSmall A side F).apply
      ((nameSmall A side F).apply ((nameLargeAtEnd A side F).apply point))) = point
    have same := reindexMap_inverse A side (tablePresentation A side F).decode (tablePresentation A side F).encode
      (fun point => (tablePresentation A side F).encode_decode point) ((nameLargeAtEnd A side F).apply point)
    rw [same]
    exact read_namedLarge A side F point

theorem atEndIso_over {d : Nat} (point : (reendpoint A side (table A side F)).total.At d) :
    ((atEndIso A side F).forward.apply point).1 = point.1 := (readLarge_base A side F _).trans
  (reindexMap_over A side (tablePresentation A side F).encode point)

theorem atEndIso_backward_reads {d : Nat} (point : F.family.total.At d) :
    ((table A side F).reindexFamilyMap (endpointMap A side)).value.apply
      ((atEndIso A side F).backward.apply point) = (name A side F).apply point := by
  refine (reindexMap_reads A side (tablePresentation A side F).decode ((nameLargeAtEnd A side F).apply point)).trans ?_
  exact congrArg (tablePresentation A side F).decode.value.apply
    (((large A side F).reindexLift (endpointMap A side)).lift_value point.1 ((nameLarge A side F).apply point) rfl)

private theorem noOppositeSlot {d e : Nat} {point : A.At d} (sub : CubeSub d e)
    (slot : (domain A side).total.At e)
    (named : slot.1 = (Cylinder A).restrict ((endpointMap A (!side)).apply point) sub) : False := by
  have position : (endPosition (e := e) (!side)) = endPosition side :=
    (endPosition_restrict (!side) sub).symm.trans ((congrArg Prod.snd named).symm.trans slot.2.down)
  have signs := (readSign_end (!side)).symm.trans ((congrArg readSign position).trans (readSign_end side))
  cases side <;> contradiction

private def oppositeValue {d : Nat} (point : A.At d) :
    ((table A side F).reindex (endpointMap A (!side))).fibre point :=
  SmallDisplayedProducts.Member.decode {
    apply sub slot named := (noOppositeSlot A side (point := point) sub slot named).elim
    atArgument sub slot named := (noOppositeSlot A side (point := point) sub slot named).elim
    natural sub slot named _ _ := (noOppositeSlot A side (point := point) sub slot named).elim
    congruent {_ sub _} _ slot named _ := (noOppositeSlot A side (point := point) sub slot named).elim }

/-- Restricting the table to the opposite signed end leaves no active
    probes, so its fibre consists of the unique empty table. -/
def oppositeEndSingleton : SingletonAlong ((table A side F).reindex (endpointMap A (!side))).projection (Map.identityMap A) where
  chosen point := ⟨⟨point, oppositeValue A side F point⟩, rfl⟩
  thin := by
    intro d point first next left right
    obtain ⟨first, firstValue⟩ := first
    obtain ⟨next, nextValue⟩ := next
    change first = point at left
    change next = point at right
    subst first
    subst next
    have same : firstValue = nextValue := by
      apply Subtype.ext
      funext e sub tag
      exact (noOppositeSlot A side (point := point) sub ⟨_, tag⟩ rfl).elim
    exact Sigma.ext rfl (heq_of_eq same)

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineSignedTables
