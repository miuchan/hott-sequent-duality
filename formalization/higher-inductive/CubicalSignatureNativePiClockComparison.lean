import CubicalSignatureNativePrefixPiEndpoints
import CubicalSignatureNativeCodeLineGeometry
import CubicalSignatureNativePrefixEndpointTotals
import CubicalPresheafPiSectionComparison

namespace NatCubical.Glue.Sections.SignatureNativePiClockComparison

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open ConstructorIdentityIntegration (NamedLine)
open SignatureNativeCodeLinePullbacks (Cylinder nameLine readLine endpointMap nameLine_endpoint)
open SignatureNativeCodeLineGeometry (cylinderMap nameLine_substitute read_nameLine)
open SignatureNativePrefixPiEndpoints (compactMap compactLift)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint constant applyPaths)
open CubicalMaps (Iso)
open SmallDisplayedProducts (fibrant encodeMap decodeMap encodeMap_decodeMap decodeMap_encodeMap)
open DependentProduct (productMap productMap_then productMap_identity ArgumentSection compactMapWithSection
  productMapWithSection_ofLift compactMapWithSection_ofLift compactMapWithSection_then compactMapWithSection_agrees
  compactMapWithSection_probe)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)

universe u

noncomputable section
set_option maxHeartbeats 1600000

private def line {A D : Context.{u}} (whole : Map A (paths D)) : NamedLine A D where
  value := whole.apply
  natural := whole.natural
  endpoint side := whole.thenMap (endpoint D side)
  end_at _ _ := rfl

/-- Evaluate the whole preserved motion at the actual generalized clock. -/
def evaluate {A D : Context.{u}} (whole : Map A (paths D)) : Map (Cylinder A) D :=
  nameLine (line whole)

theorem evaluate_signed {A D : Context.{u}} (whole : Map A (paths D)) (side : Bool) :
    (endpointMap A side).thenMap (evaluate whole) = whole.thenMap (endpoint D side) :=
  nameLine_endpoint (line whole) side

theorem evaluate_pre {A D E : Context.{u}} (base : Map A D) (whole : Map D (paths E)) :
    evaluate (base.thenMap whole) = (cylinderMap base).thenMap (evaluate whole) :=
  nameLine_substitute (line whole) base

theorem evaluate_post {A D E : Context.{u}} (whole : Map A (paths D)) (value : Map D E) :
    evaluate (whole.thenMap (applyPaths value)) = (evaluate whole).thenMap value := by
  apply Map.equal_of_apply_eq
  rintro d ⟨point, clock⟩
  induction clock using Quot.ind with
  | mk name =>
    exact value.natural (whole.apply point) (substituteNewest (name 0))

private def drop (A : Context.{u}) : Map (Cylinder A) A :=
  ⟨Prod.fst, fun _ _ => rfl⟩

private theorem evaluate_constant {A D : Context.{u}} (value : Map A D) :
    evaluate (value.thenMap (constant D)) = (drop A).thenMap value := by
  apply Map.equal_of_apply_eq
  rintro d ⟨point, clock⟩
  induction clock using Quot.ind with
  | mk name =>
    change D.restrict (D.restrict (value.apply point) CubeSub.weaken)
      (substituteNewest (name 0)) = value.apply point
    rw [D.compose]
    exact D.identity _

private def readWhole {A D : Context.{u}} (named : Map (Cylinder A) D) : Map A (paths D) :=
  ⟨(readLine named).value, (readLine named).natural⟩

private theorem readWhole_signed {A D : Context.{u}} (named : Map (Cylinder A) D) (side : Bool) :
    (readWhole named).thenMap (endpoint D side) = (endpointMap A side).thenMap named :=
  Map.equal_of_apply_eq fun point => (readLine named).end_at point side

private theorem readWhole_pre {A D E : Context.{u}} (change : Map A D) (named : Map (Cylinder D) E) :
    readWhole ((cylinderMap change).thenMap named) = change.thenMap (readWhole named) :=
  Map.equal_of_apply_eq fun point => congrArg named.apply (Prod.ext (change.natural point CubeSub.weaken).symm rfl)

private theorem readWhole_evaluate {A D : Context.{u}} (whole : Map A (paths D)) :
    readWhole (evaluate whole) = whole :=
  Map.equal_of_apply_eq fun point => congrArg (fun line => line.value point) (read_nameLine (line whole))

private theorem readWhole_post {A D E : Context.{u}} (named : Map (Cylinder A) D) (change : Map D E) :
    readWhole (named.thenMap change) = (readWhole named).thenMap (applyPaths change) :=
  rfl

section ProductLaws

variable {A D E : Context.{u}}
  {U : Fibrant.{u+1,u} A} {V : Fibrant.{u+1,u} D} {W : Fibrant.{u+1,u} E}
  {X : Fibrant.{u+1,u} U.family.total} {Y : Fibrant.{u+1,u} V.family.total} {Z : Fibrant.{u+1,u} W.family.total}
  {f : Map A D} {g : Map D E} {alternate : Map A D}

/-- Compact Π composition is the actual strict composite of the
    original section maps and their Cartesian argument lifts. -/
theorem compact_then
    (a : FamilyMap U.family.projection V.family.projection f)
    (b : FamilyMap X.family.projection Y.family.projection a.value) (al : a.Lift)
    (c : FamilyMap V.family.projection W.family.projection g)
    (d : FamilyMap Y.family.projection Z.family.projection c.value) (cl : c.Lift) :
    (compactMap a b al).thenFamily (compactMap c d cl) =
      compactMap (a.thenFamily c) (b.thenFamily d) (al.thenLift cl) := by
  apply FamilyMap.equal_of_value_eq
  intro i point
  let arg := (encodeMap U.family X.family).apply point
  let first := productMap a b al
  let next := productMap c d cl
  let read := decodeMap W.family Z.family
  exact (congrArg (fun selected => read.apply (next.value.apply selected))
      (encodeMap_decodeMap V.family Y.family (first.value.apply arg))).trans
    (congrArg (fun packed => read.apply (packed.value.apply arg)) (productMap_then a b c d al cl (al.thenLift cl)).symm)

private theorem compact_retag (same : f = alternate)
    (a : FamilyMap U.family.projection V.family.projection f)
    (b : FamilyMap X.family.projection Y.family.projection a.value) (al : a.Lift)
    (c : FamilyMap U.family.projection V.family.projection alternate)
    (d : FamilyMap X.family.projection Y.family.projection c.value) (cl : c.Lift)
    (lower : a.value = c.value) (upper : b.value = d.value) :
    (compactMap a b al).value = (compactMap c d cl).value := by
  cases same
  have domains : a = c := FamilyMap.equal_of_value_eq fun p => congrArg (fun m => m.apply p) lower
  cases domains
  have bodies : b = d := FamilyMap.equal_of_value_eq fun p => congrArg (fun m => m.apply p) upper
  cases bodies
  exact congrArg (fun choice => (compactMap a b choice).value) (FamilyMap.Lift.proofs_unique al cl)

private theorem compact_id {A : Context.{u}} (U : Fibrant.{u+1,u} A)
    (X : Fibrant.{u+1,u} U.family.total)
    (lift : (FamilyMap.identityFamily U.family.projection).Lift) :
    (compactMap (FamilyMap.identityFamily U.family.projection) (FamilyMap.identityFamily X.family.projection) lift).value =
      Map.identityMap (fibrant U X).family.total :=
  Map.equal_of_apply_eq fun point =>
    let table := (encodeMap U.family X.family).apply point
    let moves := productMap (FamilyMap.identityFamily U.family.projection) (FamilyMap.identityFamily X.family.projection) lift
    have picked : moves.value.apply table = table :=
      congrArg (fun (map : FamilyMap (DependentProduct.displayed U.family.projection X.family.projection).projection
        (DependentProduct.displayed U.family.projection X.family.projection).projection (Map.identityMap A)) =>
          map.value.apply table) (productMap_identity lift)
    (congrArg (decodeMap U.family X.family).apply picked).trans (decodeMap_encodeMap _ _ point)

end ProductLaws

section Clocked

variable {A : Context.{u}} (U : Fibrant.{u+1,u} A) (X : Fibrant.{u+1,u} U.family.total)

abbrev clocked := U.reindex (drop A)

abbrev lowerDrop := U.family.reindexFamilyMap (drop A)
abbrev lowerDropLift := U.family.reindexLift (drop A)

abbrev clockedBody := X.reindex (lowerDrop U).value

abbrev bodyDrop := X.family.reindexFamilyMap (lowerDrop U).value
abbrev bodyDropLift := X.family.reindexLift (lowerDrop U).value

def argumentClock : Map (clocked U).family.total (Cylinder U.family.total) :=
  ⟨fun point => ((lowerDrop U).value.apply point, point.1.2), fun point sub =>
    Prod.ext ((lowerDrop U).value.natural point sub) rfl⟩

private def bodyClock : Map (clockedBody U X).family.total (Cylinder X.family.total) :=
  ⟨fun point => ((bodyDrop U X).value.apply point, point.1.1.2), fun point sub =>
    Prod.ext ((bodyDrop U X).value.natural point sub) rfl⟩

abbrev productDrop := compactMap (first := clocked U) (body := clockedBody U X) (next := U) (later := X)
  (lowerDrop U) (bodyDrop U X) (lowerDropLift U)

private abbrev productDropLift : (productDrop U X).Lift :=
  compactLift (first := clocked U) (body := clockedBody U X) (next := U) (later := X)
    (lowerDrop U) (bodyDrop U X) (lowerDropLift U) (bodyDropLift U X)

private def cylinderParameter : Map (Cylinder (fibrant U X).family.total) (Cylinder A) :=
  cylinderMap (fibrant U X).family.projection

/-- Name an original compact section at the supplied clock, by the
    Cartesian lift of the actual compact product over cylinder-drop. -/
def nameSection : Map (Cylinder (fibrant U X).family.total) (fibrant (clocked U) (clockedBody U X)).family.total :=
  liftMap (productDropLift U X) (cylinderParameter U X) (drop (fibrant U X).family.total) (fun _ => rfl)

theorem nameSection_parameter :
    (nameSection U X).thenMap (fibrant (clocked U) (clockedBody U X)).family.projection = cylinderParameter U X :=
  Map.equal_of_apply_eq fun point => (productDropLift U X).lift_parameter ((cylinderParameter U X).apply point) point.1 rfl

theorem nameSection_value :
    (nameSection U X).thenMap (productDrop U X).value = drop (fibrant U X).family.total :=
  Map.equal_of_apply_eq fun point => (productDropLift U X).lift_value ((cylinderParameter U X).apply point) point.1 rfl

private theorem encoded_probe_eq {d e : Nat} {before after : (fibrant U X).family.total.At d} (same : before = after)
    (sub : CubeSub d e) (arg : U.family.total.At e)
    (beforeFits : U.family.projection.apply arg = A.restrict before.1 sub)
    (afterFits : U.family.projection.apply arg = A.restrict after.1 sub) :
    ((encodeMap U.family X.family).apply before).2.apply sub arg beforeFits =
      ((encodeMap U.family X.family).apply after).2.apply sub arg afterFits := by
  cases same
  rfl

/-- Naming a compact section at a clock reads the same original function
    on every clocked argument when that argument is viewed in the old fibre. -/
theorem nameSection_probe {d e : Nat} (point : (Cylinder (fibrant U X).family.total).At d)
    (sub : CubeSub d e) (arg : (clocked U).family.total.At e)
    (atClock : (clocked U).family.projection.apply arg =
      (Cylinder A).restrict ((nameSection U X).apply point).1 sub)
    (atOld : U.family.projection.apply ((lowerDrop U).value.apply arg) = A.restrict point.1.1 sub) :
    (bodyDrop U X).value.apply
        (((encodeMap (clocked U).family (clockedBody U X).family).apply ((nameSection U X).apply point)).2.apply
          sub arg atClock) =
      ((encodeMap U.family X.family).apply point.1).2.apply sub ((lowerDrop U).value.apply arg) atOld := by
  let named := (nameSection U X).apply point
  have read := congrArg (fun map => map.apply point) (nameSection_value U X)
  have parameter : (drop A).apply named.1 = point.1.1 := congrArg Sigma.fst read
  have fits : U.family.projection.apply ((lowerDrop U).value.apply arg) = A.restrict ((drop A).apply named.1) sub :=
    atOld.trans (congrArg (fun base => A.restrict base sub) parameter).symm
  have output := SignatureNativePrefixPiEndpoints.compact_probe (lowerDrop U) (bodyDrop U X) (lowerDropLift U)
    named sub ((lowerDrop U).value.apply arg) fits
  have original := SignatureNativePrefixPiEndpoints.argument_unique (lowerDrop U) (lowerDropLift U)
    named.1 sub ((lowerDrop U).value.apply arg) fits arg atClock rfl
  have mapped :
      ((encodeMap U.family X.family).apply ((productDrop U X).value.apply named)).2.apply sub
        ((lowerDrop U).value.apply arg) fits =
      (bodyDrop U X).value.apply (((encodeMap (clocked U).family (clockedBody U X).family).apply named).2.apply sub arg atClock) :=
    output.trans (congrArg (bodyDrop U X).value.apply (DependentProduct.Section.apply_arg_eq
      ((encodeMap (clocked U).family (clockedBody U X).family).apply named).2 sub original _ _))
  exact mapped.symm.trans (encoded_probe_eq U X read sub ((lowerDrop U).value.apply arg) fits atOld)

end Clocked

section Introduce

variable {A D : Context.{u}} {U : Fibrant.{u+1,u} A} {V : Fibrant.{u+1,u} D}
  {X : Fibrant.{u+1,u} U.family.total} {Y : Fibrant.{u+1,u} V.family.total}
  {base : Map A D}
  (lower : FamilyMap U.family.projection V.family.projection base)
  (body : FamilyMap X.family.projection Y.family.projection lower.value)
  (atClock : Map A (Cylinder D)) (named : atClock.thenMap (drop D) = base)

include named in
private theorem lowerFits {d : Nat} (point : U.family.total.At d) :
    V.family.projection.apply (lower.value.apply point) = (atClock.apply point.1).1 :=
  (lower.over point).trans (congrArg (fun m => m.apply point.1) named).symm

private def introduceLower : FamilyMap U.family.projection (clocked V).family.projection atClock :=
  ⟨liftMap (lowerDropLift V) (U.family.projection.thenMap atClock) lower.value (lowerFits lower atClock named),
    fun point => (lowerDropLift V).lift_parameter _ _ (lowerFits lower atClock named point)⟩

private theorem introduceLower_reads :
    (introduceLower lower atClock named).value.thenMap (lowerDrop V).value = lower.value :=
  Map.equal_of_apply_eq fun point => (lowerDropLift V).lift_value _ _ (lowerFits lower atClock named point)

private theorem bodyFits {d : Nat} (point : X.family.total.At d) :
    Y.family.projection.apply (body.value.apply point) =
      (lowerDrop V).value.apply ((introduceLower lower atClock named).value.apply point.1) :=
  (body.over point).trans (congrArg (fun m => m.apply point.1) (introduceLower_reads lower atClock named)).symm

private def introduceBody :
    FamilyMap X.family.projection (clockedBody V Y).family.projection (introduceLower lower atClock named).value :=
  ⟨liftMap (bodyDropLift V Y) (X.family.projection.thenMap (introduceLower lower atClock named).value)
      body.value (bodyFits lower body atClock named),
    fun point => (bodyDropLift V Y).lift_parameter _ _ (bodyFits lower body atClock named point)⟩

private theorem introduceBody_reads :
    (introduceBody lower body atClock named).value.thenMap (bodyDrop V Y).value = body.value :=
  Map.equal_of_apply_eq fun point => (bodyDropLift V Y).lift_value _ _ (bodyFits lower body atClock named point)

variable (oldLift : lower.Lift)

include named in
private theorem returnedFits {d : Nat} (parameter : A.At d) (value : (clocked V).family.total.At d)
    (fits : value.1 = atClock.apply parameter) :
    V.family.projection.apply ((lowerDrop V).value.apply value) = base.apply parameter :=
  (congrArg Prod.fst fits).trans (congrArg (fun map => map.apply parameter) named)

private def introduceLift : (introduceLower lower atClock named).Lift where
  lift parameter value fits := oldLift.lift parameter ((lowerDrop V).value.apply value) (returnedFits (V := V) atClock named parameter value fits)
  lift_parameter _ _ _ := oldLift.lift_parameter _ _ _
  lift_value parameter value fits := by
    let picked := oldLift.lift parameter ((lowerDrop V).value.apply value) (returnedFits (V := V) atClock named parameter value fits)
    apply (lowerDropLift V).ext
    · exact ((introduceLower lower atClock named).over picked).trans
        ((congrArg atClock.apply (oldLift.lift_parameter _ _ _)).trans fits.symm)
    · exact (congrArg (fun m => m.apply picked) (introduceLower_reads lower atClock named)).trans
        (oldLift.lift_value _ _ _)
  ext := by
    intro d first last sameBase sameValue
    apply oldLift.ext sameBase
    exact (congrArg (fun m => m.apply first) (introduceLower_reads lower atClock named)).symm.trans
      ((congrArg (lowerDrop V).value.apply sameValue).trans
        (congrArg (fun m => m.apply last) (introduceLower_reads lower atClock named)))

private abbrev introduced := compactMap (first := U) (body := X) (next := clocked V) (later := clockedBody V Y)
  (introduceLower lower atClock named) (introduceBody lower body atClock named) (introduceLift lower atClock named oldLift)

private theorem introduced_reads :
    (introduced lower body atClock named oldLift).value.thenMap (productDrop V Y).value =
      (compactMap lower body oldLift).value := by
  let al := introduceLower lower atClock named
  let bl := introduceBody lower body atClock named
  let ll := introduceLift lower atClock named oldLift
  exact (congrArg FamilyMap.value (compact_then al bl ll (lowerDrop V) (bodyDrop V Y) (lowerDropLift V))).trans
    (compact_retag named (al.thenFamily (lowerDrop V)) (bl.thenFamily (bodyDrop V Y))
      (ll.thenLift (lowerDropLift V)) lower body oldLift
      (introduceLower_reads lower atClock named) (introduceBody_reads lower body atClock named))

private def compactClock : Map (fibrant U X).family.total (Cylinder (fibrant V Y).family.total) where
  apply point := ((compactMap lower body oldLift).value.apply point, (atClock.apply point.1).2)
  natural point sub := Prod.ext ((compactMap lower body oldLift).value.natural point sub)
    (congrArg (fun p : (Cylinder D).At _ => p.2) (atClock.natural point.1 sub))

private theorem introduced_named :
    (introduced lower body atClock named oldLift).value = (compactClock lower body atClock oldLift).thenMap (nameSection V Y) := by
  apply Map.equal_of_apply_eq
  intro d point
  let namedPoint := (compactClock lower body atClock oldLift).apply point
  apply (productDropLift V Y).ext
  · have overBase : (cylinderParameter V Y).apply namedPoint = atClock.apply point.1 :=
      Prod.ext (((compactMap lower body oldLift).over point).trans (congrArg (fun m => m.apply point.1) named).symm) rfl
    exact ((introduced lower body atClock named oldLift).over point).trans
      (overBase.symm.trans (congrArg (fun m => m.apply namedPoint) (nameSection_parameter V Y)).symm)
  · exact (congrArg (fun m => m.apply point) (introduced_reads lower body atClock named oldLift)).trans
      (congrArg (fun m => m.apply namedPoint) (nameSection_value V Y)).symm

private theorem introduceLower_clock (point : U.family.total.At d) :
    (argumentClock V).apply ((introduceLower lower atClock named).value.apply point) =
      (lower.value.apply point, (atClock.apply point.1).2) :=
  Prod.ext (congrArg (fun m => m.apply point) (introduceLower_reads lower atClock named))
    (congrArg (fun cube : (Cylinder D).At d => cube.2) ((introduceLower lower atClock named).over point))

private theorem introduceBody_clock (point : X.family.total.At d) :
    (bodyClock V Y).apply ((introduceBody lower body atClock named).value.apply point) =
      (body.value.apply point, (atClock.apply point.1.1).2) :=
  Prod.ext (congrArg (fun m => m.apply point) (introduceBody_reads lower body atClock named))
    ((congrArg (fun arg : (clocked V).family.total.At d => arg.1.2) ((introduceBody lower body atClock named).over point)).trans
      (congrArg Prod.snd ((introduceLower lower atClock named).over point.1)))

private def dropRequest : Map ((clocked V).family.projection.pullback atClock) (V.family.projection.pullback base) where
  apply point := ⟨(point.val.1, (lowerDrop V).value.apply point.val.2),
    returnedFits (V := V) atClock named point.val.1 point.val.2 point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((lowerDrop V).value.natural point.val.2 sub))

/-- Introducing a clock retains an ordinary argument choice by dropping
    the clock from the requested value and using the original section. -/
private def introduceChoice (choice : ArgumentSection lower) : ArgumentSection (introduceLower lower atClock named) where
  choose := (dropRequest (V := V) atClock named).thenMap choice.choose
  reads := Map.equal_of_apply_eq fun point => by
    let request := (dropRequest (V := V) atClock named).apply point
    let selected := choice.choose.apply request
    refine Subtype.ext (Prod.ext (choice.parameter request) ?_)
    apply (lowerDropLift V).ext
    · exact ((introduceLower lower atClock named).over selected).trans
        ((congrArg atClock.apply (choice.parameter request)).trans point.property.symm)
    · exact (congrArg (fun map => map.apply selected) (introduceLower_reads lower atClock named)).trans
        (choice.argument request)

private abbrev introducedSection (choice : ArgumentSection lower) :=
  compactMapWithSection (U := U) (X := X) (V := clocked V) (Y := clockedBody V Y)
    (introduceLower lower atClock named) (introduceBody lower body atClock named) (introduceChoice lower atClock named choice)

private theorem introducedSection_reads (choice : ArgumentSection lower) :
    (introducedSection lower body atClock named choice).value.thenMap (productDrop V Y).value =
      (compactMapWithSection lower body choice).value := by
  let al := introduceLower lower atClock named
  let bl := introduceBody lower body atClock named
  let selected := introduceChoice lower atClock named choice
  let pulled := ArgumentSection.ofLift (lowerDropLift V)
  have reads : (selected.thenSection pulled).Agrees choice := by
    intro d parameter value firstFits nextFits
    let namedRequest : (V.family.projection.pullback (drop D)).At d := ⟨(atClock.apply parameter, value), firstFits⟩
    change choice.choose.apply ⟨(parameter, (lowerDrop V).value.apply (pulled.choose.apply namedRequest)), _⟩ =
      choice.choose.apply ⟨(parameter, value), nextFits⟩
    exact congrArg choice.choose.apply (Subtype.ext (Prod.ext rfl (pulled.argument namedRequest)))
  have dropExact : (compactMapWithSection (lowerDrop V) (bodyDrop V Y) pulled).value = (productDrop V Y).value :=
    congrArg FamilyMap.value (compactMapWithSection_ofLift (U := clocked V) (X := clockedBody V Y) (V := V) (Y := Y)
      (lowerDrop V) (bodyDrop V Y) (lowerDropLift V))
  exact (congrArg ((introducedSection lower body atClock named choice).value.thenMap) dropExact.symm).trans
    ((congrArg FamilyMap.value (compactMapWithSection_then al bl selected (lowerDrop V) (bodyDrop V Y) pulled)).trans
      (compactMapWithSection_agrees named (al.thenFamily (lowerDrop V)) (bl.thenFamily (bodyDrop V Y))
        (selected.thenSection pulled) lower body choice (introduceBody_reads lower body atClock named) reads))

private def compactClockSection (choice : ArgumentSection lower) : Map (fibrant U X).family.total (Cylinder (fibrant V Y).family.total) where
  apply point := ((compactMapWithSection lower body choice).value.apply point, (atClock.apply point.1).2)
  natural point sub := Prod.ext ((compactMapWithSection lower body choice).value.natural point sub)
    (congrArg (fun p : (Cylinder D).At _ => p.2) (atClock.natural point.1 sub))

private theorem introducedSection_named (choice : ArgumentSection lower) :
    (introducedSection lower body atClock named choice).value =
      (compactClockSection lower body atClock choice).thenMap (nameSection V Y) := by
  apply Map.equal_of_apply_eq
  intro d point
  let namedPoint := (compactClockSection lower body atClock choice).apply point
  apply (productDropLift V Y).ext
  · have overBase : (cylinderParameter V Y).apply namedPoint = atClock.apply point.1 :=
      Prod.ext (((compactMapWithSection lower body choice).over point).trans (congrArg (fun m => m.apply point.1) named).symm) rfl
    exact ((introducedSection lower body atClock named choice).over point).trans
      (overBase.symm.trans (congrArg (fun m => m.apply namedPoint) (nameSection_parameter V Y)).symm)
  · exact (congrArg (fun m => m.apply point) (introducedSection_reads lower body atClock named choice)).trans
      (congrArg (fun m => m.apply namedPoint) (nameSection_value V Y)).symm

end Introduce

section Evaluation

variable {A D : Context.{u}} {U : Fibrant.{u+1,u} A} {V : Fibrant.{u+1,u} D}
  {X : Fibrant.{u+1,u} U.family.total} {Y : Fibrant.{u+1,u} V.family.total}
  (base : Map A (paths D)) (lower : Map U.family.total (paths V.family.total))
  (body : Map X.family.total (paths Y.family.total))
  (lowerBase : lower.thenMap (applyPaths V.family.projection) = U.family.projection.thenMap base)
  (bodyBase : body.thenMap (applyPaths Y.family.projection) = X.family.projection.thenMap lower)

/-- The precise moving argument square for Π motion. A Cartesian lift
    here names a requested target argument at the full generalized clock. -/
def clockLower : FamilyMap (clocked U).family.projection V.family.projection (evaluate base) where
  value := (argumentClock U).thenMap (evaluate lower)
  over point :=
    (congrArg (fun m => m.apply ((argumentClock U).apply point)) (evaluate_post lower V.family.projection).symm).trans
      ((congrArg (fun m => (evaluate m).apply ((argumentClock U).apply point)) lowerBase).trans
        (congrArg (fun m => m.apply ((argumentClock U).apply point)) (evaluate_pre U.family.projection base)))

def clockBody : FamilyMap (clockedBody U X).family.projection Y.family.projection (clockLower base lower lowerBase).value where
  value := (bodyClock U X).thenMap (evaluate body)
  over point :=
    (congrArg (fun m => m.apply ((bodyClock U X).apply point)) (evaluate_post body Y.family.projection).symm).trans
      ((congrArg (fun m => (evaluate m).apply ((bodyClock U X).apply point)) bodyBase).trans
        (congrArg (fun m => m.apply ((bodyClock U X).apply point)) (evaluate_pre X.family.projection lower)))

/-- A natural chosen section of the clock matching map already gives
    a whole product path over the stated base motion. -/
def cylinderWithSection (choice : ArgumentSection (clockLower base lower lowerBase)) :
    Map (Cylinder (fibrant U X).family.total) (fibrant V Y).family.total :=
  (nameSection U X).thenMap (compactMapWithSection (clockLower base lower lowerBase)
    (clockBody base lower body lowerBase bodyBase) choice).value

def productMotionWithSection (choice : ArgumentSection (clockLower base lower lowerBase)) :
    Map (fibrant U X).family.total (paths (fibrant V Y).family.total) :=
  readWhole (cylinderWithSection base lower body lowerBase bodyBase choice)

theorem productMotionWithSection_projects (choice : ArgumentSection (clockLower base lower lowerBase)) :
    (productMotionWithSection base lower body lowerBase bodyBase choice).thenMap
      (applyPaths (fibrant V Y).family.projection) = (fibrant U X).family.projection.thenMap base := by
  let moved := compactMapWithSection (clockLower base lower lowerBase) (clockBody base lower body lowerBase bodyBase) choice
  let comparison := (nameSection U X).thenMap moved.value
  have projected : comparison.thenMap (fibrant V Y).family.projection =
      (cylinderMap (fibrant U X).family.projection).thenMap (evaluate base) :=
    Map.equal_of_apply_eq fun point => (moved.over ((nameSection U X).apply point)).trans
      (congrArg (evaluate base).apply (congrArg (fun map => map.apply point) (nameSection_parameter U X)))
  exact (readWhole_post comparison _).symm.trans
    ((congrArg readWhole projected).trans
      ((readWhole_pre (fibrant U X).family.projection (evaluate base)).trans
        (congrArg (fibrant U X).family.projection.thenMap (readWhole_evaluate base))))

variable (clockLift : (clockLower base lower lowerBase).Lift)

/-- The actual cylinder comparison first names the source compact
    function at the clock, then uses the moving argument lift. -/
def cylinderComparison : Map (Cylinder (fibrant U X).family.total) (fibrant V Y).family.total :=
  (nameSection U X).thenMap (compactMap (clockLower base lower lowerBase)
    (clockBody base lower body lowerBase bodyBase) clockLift).value

/-- The generic line of the actual cylinder comparison. -/
def productMotion : Map (fibrant U X).family.total (paths (fibrant V Y).family.total) :=
  readWhole (cylinderComparison base lower body lowerBase bodyBase clockLift)

theorem product_projects :
    (productMotion base lower body lowerBase bodyBase clockLift).thenMap (applyPaths (fibrant V Y).family.projection) =
      (fibrant U X).family.projection.thenMap base := by
  let moved := compactMap (clockLower base lower lowerBase) (clockBody base lower body lowerBase bodyBase) clockLift
  have projected : (cylinderComparison base lower body lowerBase bodyBase clockLift).thenMap (fibrant V Y).family.projection =
      (cylinderMap (fibrant U X).family.projection).thenMap (evaluate base) :=
    Map.equal_of_apply_eq fun point => (moved.over ((nameSection U X).apply point)).trans
      (congrArg (evaluate base).apply (congrArg (fun m => m.apply point) (nameSection_parameter U X)))
  exact (readWhole_post (cylinderComparison base lower body lowerBase bodyBase clockLift) _).symm.trans
    ((congrArg readWhole projected).trans
      ((readWhole_pre (fibrant U X).family.projection (evaluate base)).trans
        (congrArg (fibrant U X).family.projection.thenMap (readWhole_evaluate base))))

theorem productMotionWithSection_ofLift :
    productMotionWithSection base lower body lowerBase bodyBase (ArgumentSection.ofLift clockLift) =
      productMotion base lower body lowerBase bodyBase clockLift := by
  let argument := clockLower base lower lowerBase
  let values := clockBody base lower body lowerBase bodyBase
  exact congrArg (fun (product : FamilyMap
      (DependentProduct.displayed (clocked U).family.projection (clockedBody U X).family.projection).projection
      (DependentProduct.displayed V.family.projection Y.family.projection).projection (evaluate base)) =>
      readWhole ((nameSection U X).thenMap
        ((((SmallDisplayedProducts.presentation (clocked U).family (clockedBody U X).family).encode).thenFamily
          product).thenFamily (SmallDisplayedProducts.presentation V.family Y.family).decode).value))
    (productMapWithSection_ofLift argument values clockLift)

section Signed

variable (side : Bool) {signedBase : Map A D}
  (signedLower : FamilyMap U.family.projection V.family.projection signedBase)
  (signedBody : FamilyMap X.family.projection Y.family.projection signedLower.value)
  (signedLift : signedLower.Lift)
  (baseRead : base.thenMap (endpoint D side) = signedBase)
  (lowerRead : lower.thenMap (endpoint V.family.total side) = signedLower.value)
  (bodyRead : body.thenMap (endpoint Y.family.total side) = signedBody.value)

private abbrev idLow := FamilyMap.identityFamily U.family.projection
private abbrev idHigh := FamilyMap.identityFamily X.family.projection
private abbrev idPull := FamilyMap.identityLift U.family.projection

private theorem nameSection_signed :
    (endpointMap (fibrant U X).family.total side).thenMap (nameSection U X) =
      (introduced (idLow (U := U)) (idHigh (X := X)) (endpointMap A side) rfl (idPull (U := U))).value := by
  have names : compactClock (idLow (U := U)) (idHigh (X := X)) (endpointMap A side) (idPull (U := U)) =
      endpointMap (fibrant U X).family.total side :=
    Map.equal_of_apply_eq fun point => Prod.ext (congrArg (fun m => m.apply point) (compact_id U X (idPull (U := U)))) rfl
  exact (congrArg (fun m => m.thenMap (nameSection U X)) names).symm.trans
    (introduced_named (idLow (U := U)) (idHigh (X := X)) (endpointMap A side) rfl (idPull (U := U))).symm

include baseRead lowerRead bodyRead in
/-- Restriction of the compact clock comparison is exactly the given
    fixed-parameter product comparison at either signed face. -/
theorem product_signed :
    (productMotion base lower body lowerBase bodyBase clockLift).thenMap (endpoint (fibrant V Y).family.total side) =
      (compactMap signedLower signedBody signedLift).value := by
  let signLower := introduceLower (idLow (U := U)) (endpointMap A side) rfl
  let signBody := introduceBody (idLow (U := U)) (idHigh (X := X)) (endpointMap A side) rfl
  let signLift := introduceLift (idLow (U := U)) (endpointMap A side) rfl (idPull (U := U))
  let clock := clockLower base lower lowerBase
  let clockValue := clockBody base lower body lowerBase bodyBase
  have lowerExact : (signLower.thenFamily clock).value = signedLower.value := by
    apply Map.equal_of_apply_eq
    intro d point
    change (evaluate lower).apply ((argumentClock U).apply (signLower.value.apply point)) = signedLower.value.apply point
    exact (congrArg (evaluate lower).apply (introduceLower_clock (idLow (U := U)) (endpointMap A side) rfl point)).trans
      (congrArg (fun m => m.apply point) ((evaluate_signed lower side).trans lowerRead))
  have bodyExact : (signBody.thenFamily clockValue).value = signedBody.value := by
    apply Map.equal_of_apply_eq
    intro d point
    change (evaluate body).apply ((bodyClock U X).apply (signBody.value.apply point)) = signedBody.value.apply point
    exact (congrArg (evaluate body).apply (introduceBody_clock (idLow (U := U)) (idHigh (X := X))
      (endpointMap A side) rfl point)).trans (congrArg (fun m => m.apply point) ((evaluate_signed body side).trans bodyRead))
  exact (readWhole_signed (cylinderComparison base lower body lowerBase bodyBase clockLift) side).trans
    ((congrArg (fun m => m.thenMap (compactMap clock clockValue clockLift).value) (nameSection_signed (U := U) (X := X) side)).trans
      ((congrArg FamilyMap.value (compact_then signLower signBody signLift clock clockValue clockLift)).trans
        (compact_retag ((evaluate_signed base side).trans baseRead) (signLower.thenFamily clock)
          (signBody.thenFamily clockValue) (signLift.thenLift clockLift) signedLower signedBody signedLift lowerExact bodyExact)))

/-- The actual matching request at a signed clock. -/
def signedRequest {d : Nat} (parameter : A.At d) (arg : V.family.total.At d)
    (fits : V.family.projection.apply arg = signedBase.apply parameter) :
    (V.family.projection.pullback (evaluate base)).At d :=
  ⟨((endpointMap A side).apply parameter, arg),
    fits.trans (congrArg (fun map => map.apply parameter) ((evaluate_signed base side).trans baseRead)).symm⟩

/-- To compare at a signed face, compare the original arguments chosen
    by the full-clock section and the signed section at that request. -/
def SignedChoiceAgreement (choice : ArgumentSection (clockLower base lower lowerBase))
    (signedChoice : ArgumentSection signedLower) : Prop :=
  ∀ {d : Nat} (parameter : A.At d) (arg : V.family.total.At d)
    (fits : V.family.projection.apply arg = signedBase.apply parameter),
    (lowerDrop U).value.apply (choice.choose.apply (signedRequest base side baseRead parameter arg fits)) =
      signedChoice.choose.apply ⟨(parameter, arg), fits⟩

include lowerRead bodyRead in
/-- Compatible signed argument choices yield the original signed
    evaluation of the compact product without uniqueness at a full clock. -/
theorem productMotionWithSection_signed (choice : ArgumentSection (clockLower base lower lowerBase))
    (signedChoice : ArgumentSection signedLower)
    (agreement : SignedChoiceAgreement base lower lowerBase side signedLower baseRead choice signedChoice) :
    (productMotionWithSection base lower body lowerBase bodyBase choice).thenMap (endpoint (fibrant V Y).family.total side) =
      (compactMapWithSection signedLower signedBody signedChoice).value := by
  let signLower := introduceLower (idLow (U := U)) (endpointMap A side) rfl
  let signBody := introduceBody (idLow (U := U)) (idHigh (X := X)) (endpointMap A side) rfl
  let signLift := introduceLift (idLow (U := U)) (endpointMap A side) rfl (idPull (U := U))
  let inserted := ArgumentSection.ofLift signLift
  let clock := clockLower base lower lowerBase
  let clockValue := clockBody base lower body lowerBase bodyBase
  have lowerExact : (signLower.thenFamily clock).value = signedLower.value := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (evaluate lower).apply (introduceLower_clock (idLow (U := U)) (endpointMap A side) rfl point)).trans
      (congrArg (fun m => m.apply point) ((evaluate_signed lower side).trans lowerRead))
  have bodyExact : (signBody.thenFamily clockValue).value = signedBody.value := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (evaluate body).apply (introduceBody_clock (idLow (U := U)) (idHigh (X := X))
      (endpointMap A side) rfl point)).trans (congrArg (fun m => m.apply point) ((evaluate_signed body side).trans bodyRead))
  have chooses : (inserted.thenSection choice).Agrees signedChoice := by
    intro d parameter arg firstFits nextFits
    exact agreement parameter arg nextFits
  have insertedAt : (endpointMap (fibrant U X).family.total side).thenMap (nameSection U X) =
      (compactMapWithSection signLower signBody inserted).value :=
    (nameSection_signed (U := U) (X := X) side).trans
      (congrArg FamilyMap.value (compactMapWithSection_ofLift signLower signBody signLift)).symm
  let move := compactMapWithSection clock clockValue choice
  exact (readWhole_signed (cylinderWithSection base lower body lowerBase bodyBase choice) side).trans
    ((congrArg (fun m => m.thenMap move.value) insertedAt).trans
      ((congrArg FamilyMap.value (compactMapWithSection_then signLower signBody inserted clock clockValue choice)).trans
        (compactMapWithSection_agrees ((evaluate_signed base side).trans baseRead) (signLower.thenFamily clock)
          (signBody.thenFamily clockValue) (inserted.thenSection choice) signedLower signedBody signedChoice bodyExact chooses)))

end Signed

section Stationary

variable {R : Context.{u}} {W : Fibrant.{u+1,u} R} {Z : Fibrant.{u+1,u} W.family.total}
  {drawBase : Map R A} {endBase : Map R D}
  (drawLower : FamilyMap W.family.projection U.family.projection drawBase)
  (drawBody : FamilyMap Z.family.projection X.family.projection drawLower.value)
  (drawLift : drawLower.Lift)
  (endLower : FamilyMap W.family.projection V.family.projection endBase)
  (endBody : FamilyMap Z.family.projection Y.family.projection endLower.value)
  (endLift : endLower.Lift)
  (baseGraph : drawBase.thenMap base = endBase.thenMap (constant D))
  (lowerGraph : drawLower.value.thenMap lower = endLower.value.thenMap (constant V.family.total))
  (bodyGraph : drawBody.value.thenMap body = endBody.value.thenMap (constant Y.family.total))

private abbrev drawLow := (lowerDrop W).thenFamily drawLower
private abbrev drawHigh := (bodyDrop W Z).thenFamily drawBody
private abbrev drawPull := (lowerDropLift W).thenLift drawLift
private abbrev clockGraphLower :=
  introduceLower (U := clocked W) (V := U) (base := (drop R).thenMap drawBase) (drawLow drawLower) (cylinderMap drawBase) rfl
private abbrev clockGraphBody :=
  introduceBody (U := clocked W) (V := U) (X := clockedBody W Z) (Y := X)
    (base := (drop R).thenMap drawBase) (drawLow drawLower) (drawHigh drawLower drawBody) (cylinderMap drawBase) rfl
private abbrev clockGraphLift : (clockGraphLower drawLower).Lift :=
  introduceLift (U := clocked W) (V := U) (base := (drop R).thenMap drawBase)
    (drawLow drawLower) (cylinderMap drawBase) rfl (drawPull drawLower drawLift)

private abbrev drawProduct :=
  compactMap (first := W) (body := Z) (next := U) (later := X) drawLower drawBody drawLift

private abbrev clockGraphProduct :=
  compactMap (first := clocked W) (body := clockedBody W Z) (next := clocked U) (later := clockedBody U X)
    (clockGraphLower drawLower) (clockGraphBody drawLower drawBody) (clockGraphLift drawLower drawLift)

private theorem clockGraph_named :
    (nameSection W Z).thenMap (clockGraphProduct drawLower drawBody drawLift).value =
      (cylinderMap (drawProduct drawLower drawBody drawLift).value).thenMap (nameSection U X) := by
  let lc := drawLow drawLower
  let hc := drawHigh drawLower drawBody
  let pull := drawPull drawLower drawLift
  let dropped := productDrop W Z
  let drawn := drawProduct drawLower drawBody drawLift
  let shift := compactClock (U := clocked W) (X := clockedBody W Z) (V := U) (Y := X) lc hc (cylinderMap drawBase) pull
  have reads : (compactMap (first := clocked W) (body := clockedBody W Z) (next := U) (later := X) lc hc pull).value =
      dropped.value.thenMap drawn.value :=
    (congrArg FamilyMap.value
      (compact_then (U := clocked W) (X := clockedBody W Z) (V := W) (Y := Z) (W := U) (Z := X)
        (lowerDrop W) (bodyDrop W Z) (lowerDropLift W) drawLower drawBody drawLift)).symm
  have names : (nameSection W Z).thenMap shift = cylinderMap drawn.value := by
    apply Map.equal_of_apply_eq
    intro d point
    apply Prod.ext
    · exact (congrArg (fun m => m.apply ((nameSection W Z).apply point)) reads).trans
        (congrArg drawn.value.apply (congrArg (fun m => m.apply point) (nameSection_value W Z)))
    · exact congrArg (fun m => (m.apply point).2) (nameSection_parameter W Z)
  exact (congrArg (nameSection W Z).thenMap
    (introduced_named (U := clocked W) (X := clockedBody W Z) (V := U) (Y := X) lc hc (cylinderMap drawBase) rfl pull)).trans
    (congrArg (fun m => m.thenMap (nameSection U X)) names)

private abbrev endProduct :=
  compactMap (first := W) (body := Z) (next := V) (later := Y) endLower endBody endLift

include baseGraph lowerGraph bodyGraph in
/-- After the original model graph, the complete compact Π trajectory
    is the stationary trajectory of the original strict comparison. -/
theorem product_graph :
    (drawProduct drawLower drawBody drawLift).value.thenMap (productMotion base lower body lowerBase bodyBase clockLift) =
      (endProduct endLower endBody endLift).value.thenMap (constant (fibrant V Y).family.total) := by
  let first := clockGraphLower drawLower
  let firstBody := clockGraphBody drawLower drawBody
  let firstLift := clockGraphLift drawLower drawLift
  let closing := clockLower base lower lowerBase
  let closingBody := clockBody base lower body lowerBase bodyBase
  have bases : (cylinderMap drawBase).thenMap (evaluate base) = (drop R).thenMap endBase :=
    (evaluate_pre drawBase base).symm.trans
      ((congrArg evaluate baseGraph).trans (evaluate_constant endBase))
  have lowers : (first.thenFamily closing).value = ((lowerDrop W).thenFamily endLower).value := by
    apply Map.equal_of_apply_eq
    intro d point
    change (evaluate lower).apply ((argumentClock U).apply (first.value.apply point)) =
      endLower.value.apply ((lowerDrop W).value.apply point)
    have named := introduceLower_clock (drawLow drawLower) (cylinderMap drawBase) rfl point
    have motion := (evaluate_pre drawLower.value lower).symm.trans ((congrArg evaluate lowerGraph).trans
      (evaluate_constant endLower.value))
    exact (congrArg (evaluate lower).apply named).trans
      (congrArg (fun m => m.apply ((argumentClock W).apply point)) motion)
  have bodies : (firstBody.thenFamily closingBody).value = ((bodyDrop W Z).thenFamily endBody).value := by
    apply Map.equal_of_apply_eq
    intro d point
    change (evaluate body).apply ((bodyClock U X).apply (firstBody.value.apply point)) =
      endBody.value.apply ((bodyDrop W Z).value.apply point)
    have named := introduceBody_clock (drawLow drawLower) (drawHigh drawLower drawBody) (cylinderMap drawBase) rfl point
    have motion := (evaluate_pre drawBody.value body).symm.trans ((congrArg evaluate bodyGraph).trans
      (evaluate_constant endBody.value))
    exact (congrArg (evaluate body).apply named).trans
      (congrArg (fun m => m.apply ((bodyClock W Z).apply point)) motion)
  let clockedDraw := clockGraphProduct drawLower drawBody drawLift
  let clocks := compactMap (first := clocked U) (body := clockedBody U X) (next := V) (later := Y) closing closingBody clockLift
  let direct := endProduct endLower endBody endLift
  have comparison : clockedDraw.value.thenMap clocks.value = (productDrop W Z).value.thenMap direct.value :=
    (congrArg FamilyMap.value
      (compact_then (U := clocked W) (X := clockedBody W Z) (V := clocked U) (Y := clockedBody U X)
        (W := V) (Z := Y) first firstBody firstLift closing closingBody clockLift)).trans
      ((compact_retag (U := clocked W) (X := clockedBody W Z) (V := V) (Y := Y)
        bases (first.thenFamily closing) (firstBody.thenFamily closingBody)
        (firstLift.thenLift clockLift) ((lowerDrop W).thenFamily endLower) ((bodyDrop W Z).thenFamily endBody)
        ((lowerDropLift W).thenLift endLift) lowers bodies).trans
        (congrArg FamilyMap.value (compact_then (U := clocked W) (X := clockedBody W Z)
          (V := W) (Y := Z) (W := V) (Z := Y) (lowerDrop W) (bodyDrop W Z) (lowerDropLift W) endLower endBody endLift)).symm)
  have cylinderRead :
      (cylinderMap (drawProduct drawLower drawBody drawLift).value).thenMap
        (cylinderComparison base lower body lowerBase bodyBase clockLift) =
      (drop (fibrant W Z).family.total).thenMap (endProduct endLower endBody endLift).value :=
    (congrArg (fun m => m.thenMap clocks.value)
      (clockGraph_named drawLower drawBody drawLift).symm).trans
      ((congrArg (nameSection W Z).thenMap comparison).trans
        (congrArg (fun m => m.thenMap (endProduct endLower endBody endLift).value) (nameSection_value W Z)))
  exact (readWhole_pre (drawProduct drawLower drawBody drawLift).value
    (cylinderComparison base lower body lowerBase bodyBase clockLift)).symm.trans
      ((congrArg readWhole cylinderRead).trans
        ((congrArg readWhole (evaluate_constant (endProduct endLower endBody endLift).value).symm).trans
          (readWhole_evaluate ((endProduct endLower endBody endLift).value.thenMap (constant (fibrant V Y).family.total)))))

def clockGraphArgument (drawChoice : ArgumentSection drawLower) : ArgumentSection (clockGraphLower drawLower) :=
  introduceChoice (U := clocked W) (V := U) (base := (drop R).thenMap drawBase)
    (drawLow drawLower) (cylinderMap drawBase) rfl
    ((ArgumentSection.ofLift (lowerDropLift W)).thenSection drawChoice)

private abbrev clockGraphSection (drawChoice : ArgumentSection drawLower) :=
  compactMapWithSection (U := clocked W) (X := clockedBody W Z) (V := clocked U) (Y := clockedBody U X)
    (clockGraphLower drawLower) (clockGraphBody drawLower drawBody) (clockGraphArgument drawLower drawChoice)

private theorem clockGraph_namedWithSection (drawChoice : ArgumentSection drawLower) :
    (nameSection W Z).thenMap (clockGraphSection drawLower drawBody drawChoice).value =
      (cylinderMap (compactMapWithSection drawLower drawBody drawChoice).value).thenMap (nameSection U X) := by
  let first := drawLow drawLower
  let firstBody := drawHigh drawLower drawBody
  let dropChoice := ArgumentSection.ofLift (lowerDropLift W)
  let combined := dropChoice.thenSection drawChoice
  let drawn := compactMapWithSection drawLower drawBody drawChoice
  let dropped := productDrop W Z
  have reads : (compactMapWithSection (U := clocked W) (X := clockedBody W Z) (V := U) (Y := X)
      first firstBody combined).value = dropped.value.thenMap drawn.value := by
    have compose := congrArg FamilyMap.value (compactMapWithSection_then
      (U := clocked W) (X := clockedBody W Z) (V := W) (Y := Z) (W := U) (Z := X)
      (lowerDrop W) (bodyDrop W Z) dropChoice drawLower drawBody drawChoice)
    have dropRead : (compactMapWithSection (lowerDrop W) (bodyDrop W Z) dropChoice).value = dropped.value :=
      congrArg FamilyMap.value (compactMapWithSection_ofLift (U := clocked W) (X := clockedBody W Z) (V := W) (Y := Z)
        (lowerDrop W) (bodyDrop W Z) (lowerDropLift W))
    exact compose.symm.trans (congrArg (fun map => map.thenMap drawn.value) dropRead)
  have names : (nameSection W Z).thenMap
      (compactClockSection (U := clocked W) (X := clockedBody W Z) (V := U) (Y := X)
        first firstBody (cylinderMap drawBase) combined) = cylinderMap drawn.value := by
    apply Map.equal_of_apply_eq
    intro d point
    apply Prod.ext
    · exact (congrArg (fun m => m.apply ((nameSection W Z).apply point)) reads).trans
        (congrArg drawn.value.apply (congrArg (fun m => m.apply point) (nameSection_value W Z)))
    · exact congrArg (fun m => (m.apply point).2) (nameSection_parameter W Z)
  exact (congrArg (nameSection W Z).thenMap
    (introducedSection_named (U := clocked W) (X := clockedBody W Z) (V := U) (Y := X) (base := (drop R).thenMap drawBase)
      first firstBody (cylinderMap drawBase) rfl combined)).trans
    (congrArg (fun m => m.thenMap (nameSection U X)) names)

/-- The section used while comparing the stationary graph must agree
    with the section of the direct comparison at the same request. -/
def GraphChoiceAgreement (choice : ArgumentSection (clockLower base lower lowerBase))
    (drawChoice : ArgumentSection drawLower) (endChoice : ArgumentSection endLower) : Prop :=
  ((clockGraphArgument drawLower drawChoice).thenSection choice).Agrees
    ((ArgumentSection.ofLift (lowerDropLift W)).thenSection endChoice)

include baseGraph bodyGraph in
/-- With compatible choices, the path comparison on the stationary
    model graph is the constant direct comparison. -/
theorem productMotionWithSection_graph (choice : ArgumentSection (clockLower base lower lowerBase))
    (drawChoice : ArgumentSection drawLower) (endChoice : ArgumentSection endLower)
    (agreement : GraphChoiceAgreement base lower lowerBase drawLower endLower choice drawChoice endChoice) :
    (compactMapWithSection drawLower drawBody drawChoice).value.thenMap (productMotionWithSection base lower body lowerBase bodyBase choice) =
      (compactMapWithSection endLower endBody endChoice).value.thenMap (constant (fibrant V Y).family.total) := by
  let first := clockGraphLower drawLower
  let firstBody := clockGraphBody drawLower drawBody
  let closing := clockLower base lower lowerBase
  let closingBody := clockBody base lower body lowerBase bodyBase
  let firstChoice := clockGraphArgument drawLower drawChoice
  let dropChoice := ArgumentSection.ofLift (lowerDropLift W)
  let clockedDraw := clockGraphSection drawLower drawBody drawChoice
  let clocks := compactMapWithSection (U := clocked U) (X := clockedBody U X) (V := V) (Y := Y) closing closingBody choice
  let direct := compactMapWithSection endLower endBody endChoice
  have bases : (cylinderMap drawBase).thenMap (evaluate base) = (drop R).thenMap endBase :=
    (evaluate_pre drawBase base).symm.trans
      ((congrArg evaluate baseGraph).trans (evaluate_constant endBase))
  have bodies : (firstBody.thenFamily closingBody).value = ((bodyDrop W Z).thenFamily endBody).value := by
    apply Map.equal_of_apply_eq
    intro d point
    change (evaluate body).apply ((bodyClock U X).apply (firstBody.value.apply point)) =
      endBody.value.apply ((bodyDrop W Z).value.apply point)
    have named := introduceBody_clock (drawLow drawLower) (drawHigh drawLower drawBody) (cylinderMap drawBase) rfl point
    have motion := (evaluate_pre drawBody.value body).symm.trans ((congrArg evaluate bodyGraph).trans
      (evaluate_constant endBody.value))
    exact (congrArg (evaluate body).apply named).trans
      (congrArg (fun m => m.apply ((bodyClock W Z).apply point)) motion)
  have dropRead : (compactMapWithSection (lowerDrop W) (bodyDrop W Z) dropChoice).value = (productDrop W Z).value :=
    congrArg FamilyMap.value (compactMapWithSection_ofLift (U := clocked W) (X := clockedBody W Z) (V := W) (Y := Z)
      (lowerDrop W) (bodyDrop W Z) (lowerDropLift W))
  have comparison : clockedDraw.value.thenMap clocks.value = (productDrop W Z).value.thenMap direct.value :=
    (congrArg FamilyMap.value (compactMapWithSection_then (U := clocked W) (X := clockedBody W Z) (V := clocked U)
      (Y := clockedBody U X) (W := V) (Z := Y) first firstBody firstChoice closing closingBody choice)).trans
      ((compactMapWithSection_agrees (U := clocked W) (X := clockedBody W Z) (V := V) (Y := Y) bases
        (first.thenFamily closing) (firstBody.thenFamily closingBody) (firstChoice.thenSection choice)
        ((lowerDrop W).thenFamily endLower) ((bodyDrop W Z).thenFamily endBody) (dropChoice.thenSection endChoice)
        bodies agreement).trans
        ((congrArg FamilyMap.value (compactMapWithSection_then (U := clocked W) (X := clockedBody W Z) (V := W) (Y := Z)
          (W := V) (Z := Y) (lowerDrop W) (bodyDrop W Z) dropChoice endLower endBody endChoice)).symm.trans
          (congrArg (fun map => map.thenMap direct.value) dropRead)))
  let drawn := compactMapWithSection drawLower drawBody drawChoice
  have cylinderRead : (cylinderMap drawn.value).thenMap (cylinderWithSection base lower body lowerBase bodyBase choice) =
      (drop (fibrant W Z).family.total).thenMap direct.value :=
    (congrArg (fun m => m.thenMap clocks.value) (clockGraph_namedWithSection drawLower drawBody drawChoice).symm).trans
      ((congrArg (nameSection W Z).thenMap comparison).trans
        (congrArg (fun map => map.thenMap direct.value) (nameSection_value W Z)))
  exact (readWhole_pre drawn.value (cylinderWithSection base lower body lowerBase bodyBase choice)).symm.trans
    ((congrArg readWhole cylinderRead).trans
      ((congrArg readWhole (evaluate_constant direct.value).symm).trans
        (readWhole_evaluate (direct.value.thenMap (constant (fibrant V Y).family.total)))))

/-- A weaker stationary requirement. Only the argument actually chosen
    at the clock has to be presented by the drawer graph. -/
def GraphArguments (choice : ArgumentSection (clockLower base lower lowerBase))
    (endChoice : ArgumentSection endLower) : Prop :=
  ∀ {d : Nat} (parameter : (Cylinder R).At d) (arg : V.family.total.At d)
    (clockFits : V.family.projection.apply arg = (evaluate base).apply ((cylinderMap drawBase).apply parameter))
    (endFits : V.family.projection.apply arg = endBase.apply parameter.1),
    (lowerDrop U).value.apply (choice.choose.apply ⟨((cylinderMap drawBase).apply parameter, arg), clockFits⟩) =
      drawLower.value.apply (endChoice.choose.apply ⟨(parameter.1, arg), endFits⟩)

section OverGraph

variable {Q : Context.{u}} (original : Map Q (fibrant W Z).family.total)
  (drawn : Map Q (fibrant U X).family.total)
  (drawnBase : drawn.thenMap (fibrant U X).family.projection =
    (original.thenMap (fibrant W Z).family.projection).thenMap drawBase)

/-- Compare two actual compact sections at the arguments from the drawer
    graph. No choice of preimage is required for other arguments. -/
def GraphFunctions : Prop :=
  ∀ {d e : Nat} (point : Q.At d) (sub : CubeSub d e) (arg : W.family.total.At e)
    (oldFits : W.family.projection.apply arg = R.restrict (original.apply point).1 sub)
    (drawnFits : U.family.projection.apply (drawLower.value.apply arg) = A.restrict (drawn.apply point).1 sub),
    ((encodeMap U.family X.family).apply (drawn.apply point)).2.apply sub (drawLower.value.apply arg) drawnFits =
      drawBody.value.apply (((encodeMap W.family Z.family).apply (original.apply point)).2.apply sub arg oldFits)

include baseGraph bodyGraph drawnBase in
/-- Stationary comparison holds on actual sections agreeing along the
    drawer graph, provided the clock section lands there at the demanded
    arguments. A total section of the drawer is unnecessary. -/
theorem productMotionWithSection_graphOn (choice : ArgumentSection (clockLower base lower lowerBase))
    (endChoice : ArgumentSection endLower)
    (arguments : GraphArguments base lower lowerBase drawLower endLower choice endChoice)
    (functions : GraphFunctions drawLower drawBody original drawn) :
    drawn.thenMap (productMotionWithSection base lower body lowerBase bodyBase choice) =
      (original.thenMap (compactMapWithSection endLower endBody endChoice).value).thenMap
        (constant (fibrant V Y).family.total) := by
  let direct := compactMapWithSection endLower endBody endChoice
  let clock := clockLower base lower lowerBase
  let values := clockBody base lower body lowerBase bodyBase
  let transport := compactMapWithSection clock values choice
  have bases : (cylinderMap drawBase).thenMap (evaluate base) = (drop R).thenMap endBase :=
    (evaluate_pre drawBase base).symm.trans ((congrArg evaluate baseGraph).trans (evaluate_constant endBase))
  have stays : (cylinderMap drawBody.value).thenMap (evaluate body) = (drop Z.family.total).thenMap endBody.value :=
    (evaluate_pre drawBody.value body).symm.trans ((congrArg evaluate bodyGraph).trans (evaluate_constant endBody.value))
  have agrees : (cylinderMap drawn).thenMap (cylinderWithSection base lower body lowerBase bodyBase choice) =
      (drop Q).thenMap (original.thenMap direct.value) := by
    apply Map.equal_of_apply_eq
    intro d point
    let source := original.apply point.1
    let above := drawn.apply point.1
    let pictured := (above, point.2)
    let sectionValue := (nameSection U X).apply pictured
    let moved := transport.value.apply sectionValue
    let result := direct.value.apply source
    have atDrawn : above.1 = drawBase.apply source.1 := congrArg (fun map => map.apply point.1) drawnBase
    have named : sectionValue.1 = (above.1, point.2) :=
      congrArg (fun map => map.apply pictured) (nameSection_parameter U X)
    have baseAtClock : sectionValue.1 = (cylinderMap drawBase).apply (source.1, point.2) :=
      named.trans (Prod.ext atDrawn rfl)
    have outputBase : moved.1 = result.1 :=
      (transport.over sectionValue).trans ((congrArg (evaluate base).apply baseAtClock).trans
        ((congrArg (fun map => map.apply (source.1, point.2)) bases).trans (direct.over source).symm))
    have encoded : (encodeMap V.family Y.family).apply moved = (encodeMap V.family Y.family).apply result := by
      refine Sigma.ext outputBase ?_
      apply DependentProduct.Section.dependent_ext outputBase
      intro e sub arg clockFits ordinaryFits
      let parameter := (Cylinder R).restrict (source.1, point.2) sub
      have parameterNames : (Cylinder A).restrict sectionValue.1 sub = (cylinderMap drawBase).apply parameter :=
        (congrArg (fun p => (Cylinder A).restrict p sub) baseAtClock).trans ((cylinderMap drawBase).natural _ sub)
      have endFits : V.family.projection.apply arg = endBase.apply parameter.1 :=
        ordinaryFits.trans (endBase.natural source.1 sub)
      let clockRequest := (⟨((Cylinder A).restrict sectionValue.1 sub, arg),
        clockFits.trans ((evaluate base).natural sectionValue.1 sub)⟩ : (V.family.projection.pullback (evaluate base)).At e)
      let chosen := choice.choose.apply clockRequest
      let below := endChoice.choose.apply ⟨(parameter.1, arg), endFits⟩
      let lowerArg := (lowerDrop U).value.apply chosen
      have drawArg : lowerArg = drawLower.value.apply below := by
        have clockAtGraph : V.family.projection.apply arg = (evaluate base).apply ((cylinderMap drawBase).apply parameter) :=
          clockRequest.property.trans (congrArg (evaluate base).apply parameterNames)
        have sameRequest : clockRequest = ⟨((cylinderMap drawBase).apply parameter, arg), clockAtGraph⟩ :=
          Subtype.ext (Prod.ext parameterNames rfl)
        exact (congrArg (fun request => (lowerDrop U).value.apply (choice.choose.apply request)) sameRequest).trans
          (arguments parameter arg clockAtGraph endFits)
      have atChosen : (clocked U).family.projection.apply chosen = (Cylinder A).restrict sectionValue.1 sub :=
        choice.parameter clockRequest
      have sourceFits : U.family.projection.apply lowerArg = A.restrict above.1 sub :=
        (congrArg Prod.fst atChosen).trans (congrArg (fun place => A.restrict place sub) (congrArg Prod.fst named))
      have belowFits : W.family.projection.apply below = R.restrict source.1 sub := endChoice.parameter _
      let earlier := ((encodeMap (clocked U).family (clockedBody U X).family).apply sectionValue).2.apply sub chosen atChosen
      let belowValue := ((encodeMap W.family Z.family).apply source).2.apply sub below belowFits
      have earlierReads : (bodyDrop U X).value.apply earlier = drawBody.value.apply belowValue := by
        have chart := nameSection_probe U X pictured sub chosen atChosen sourceFits
        have atGraph := functions point.1 sub below belowFits ((congrArg U.family.projection.apply drawArg).symm.trans sourceFits)
        exact chart.trans ((DependentProduct.Section.apply_arg_eq ((encodeMap U.family X.family).apply above).2
          sub drawArg _ _).trans atGraph)
      have time : chosen.1.2 = parameter.2 := congrArg Prod.snd (atChosen.trans parameterNames)
      have arrowReads : values.value.apply earlier = endBody.value.apply belowValue := by
        have applied := ((encodeMap (clocked U).family (clockedBody U X).family).apply sectionValue).2.atArgument sub chosen atChosen
        have earlierTime : earlier.1.1.2 = parameter.2 := (congrArg (fun arg : (clocked U).family.total.At e => arg.1.2) applied).trans time
        change (evaluate body).apply ((bodyDrop U X).value.apply earlier, earlier.1.1.2) = _
        exact (congrArg (evaluate body).apply (Prod.ext earlierReads earlierTime)).trans
          (congrArg (fun map => map.apply (belowValue, parameter.2)) stays)
      exact (compactMapWithSection_probe clock values choice sectionValue sub arg clockFits).trans
        (arrowReads.trans (compactMapWithSection_probe endLower endBody endChoice source sub arg ordinaryFits).symm)
    exact (decodeMap_encodeMap V.family Y.family moved).symm.trans
      ((congrArg (decodeMap V.family Y.family).apply encoded).trans (decodeMap_encodeMap V.family Y.family result))
  exact (readWhole_pre drawn (cylinderWithSection base lower body lowerBase bodyBase choice)).symm.trans
    ((congrArg readWhole agrees).trans
      ((congrArg readWhole (evaluate_constant (original.thenMap direct.value)).symm).trans
        (readWhole_evaluate ((original.thenMap direct.value).thenMap (constant (fibrant V Y).family.total)))))

end OverGraph

end Stationary

end Evaluation

end
end NatCubical.Glue.Sections.SignatureNativePiClockComparison
