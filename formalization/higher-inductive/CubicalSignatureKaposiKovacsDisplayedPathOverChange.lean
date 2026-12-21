import CubicalSignatureKaposiKovacsDisplayedRules
import CubicalStrictSmallPathKan

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathOverChange

open SignatureKaposiKovacsDisplayedRules (Endpoints overLine)
open BoundSides (CubeSub)

universe u v w x y a b c d

noncomputable section

/-- The ordinary read of a weakened code is the same selected name
at the displayed parameter once the erasure square commutes. -/
theorem selected_name {Old : Presheaf.{v}} {Next : Presheaf.{w}} {P : Presheaf.{x}} {Q : Presheaf.{y}}
    (before : Map P Old) (after : Map Q Next) (original : Map Next Old) (parameter : Map Q P)
    (oldCode : Map Old russellUniverse.{u}) (nextCode : Map Next russellUniverse.{u})
    (square : after.thenMap original = parameter.thenMap before)
    (reads : nextCode = original.thenMap oldCode) :
    parameter.thenMap (before.thenMap oldCode) = after.thenMap nextCode :=
  (congrArg (fun map => map.thenMap oldCode) square.symm).trans (congrArg after.thenMap reads.symm)

section Paths

variable {Old : Presheaf.{v}} {New : Presheaf.{w}} {B : Presheaf.{x}} {C : Presheaf.{y}}
  (old : Fibrant.{v,u} Old) (next : Fibrant.{w,u} New)
  (oldLine : PathLine B old.family.projection) (nextLine : PathLine C next.family.projection)
  (change : Map C B) (ambient : Map New Old)
  (chosen : old.reindex ambient = next)

abbrev ambientMap :=
  old.family.realizedMap ambient (congrArg Fibrant.family chosen)

abbrev ambientLift :=
  old.family.realizedLift ambient (congrArg Fibrant.family chosen)

/-- The chosen ambient projection preserves the complete universal
decoded value, not just its Russell name. -/
theorem ambient_universal :
    (ambientMap old next ambient chosen).value.thenMap (Russell.classifyTotal old).value =
      (Russell.classifyTotal next).value := by
  apply Map.equal_of_apply_eq
  intro n entry
  let projection := ambientMap old next ambient chosen
  let classifies := (congrArg Fibrant.classify chosen).symm.trans (StrictSmallDisplayedPaths.classify_change old ambient)
  have oldAt := (Russell.classifyTotal old).over (projection.value.apply entry)
  have nextAt := (Russell.classifyTotal next).over entry
  have sameCode : old.classify.apply (ambient.apply (next.family.projection.apply entry)) =
      next.classify.apply (next.family.projection.apply entry) :=
    congrArg (fun map => map.apply (next.family.projection.apply entry)) classifies.symm
  exact Sigma.ext (oldAt.trans ((congrArg old.classify.apply (projection.over entry)).trans (sameCode.trans nextAt.symm)))
    ((Russell.classifyTotal_value old (projection.value.apply entry)).trans
      ((old.family.realizedMap_value ambient (congrArg Fibrant.family chosen) entry).trans
        (Russell.classifyTotal_value next entry).symm))

/-- Two actual values agree under the ambient projection once both
their base site and their universal decoded element agree. -/
theorem ambient_value_at {n : Nat} (nextValue : next.family.total.At n) (oldValue : old.family.total.At n)
    (site : ambient.apply (next.family.projection.apply nextValue) = old.family.projection.apply oldValue)
    (same : (Russell.classifyTotal next).value.apply nextValue = (Russell.classifyTotal old).value.apply oldValue) :
    (ambientMap old next ambient chosen).value.apply nextValue = oldValue := by
  apply (Russell.classifyLift old).ext
  · exact ((ambientMap old next ambient chosen).over nextValue).trans site
  · exact (congrArg (fun map => map.apply nextValue) (ambient_universal old next ambient chosen)).trans same

private theorem line_equal {A : Presheaf.{a}} {F : Presheaf.{b}} {X : Presheaf.{c}}
    {projection : Map F X} {left right : PathLine A projection}
    (whole : ∀ {n} (parameter : A.At n), left.line parameter = right.line parameter)
    (ends : ∀ side, left.endpoint side = right.endpoint side) : left = right := by
  cases left with
  | mk leftLine leftNatural leftEnd leftAt =>
    cases right with
    | mk rightLine rightNatural rightEnd rightAt =>
      have agree : @leftLine = @rightLine := funext fun _ => funext fun value => whole value
      cases agree
      have endpoint : leftEnd = rightEnd := funext ends
      cases endpoint
      rfl

/-- Use the entire next line as the shape of the pullback, without
replacing it by its endpoints. -/
def shape
    (whole : ∀ {n} (parameter : C.At n), ambient.apply (nextLine.line parameter) = oldLine.line (change.apply parameter)) :
    PathLine.LinePull oldLine change ambient where
  line := nextLine.line
  natural := nextLine.natural
  over := whole

variable (whole : ∀ {n} (parameter : C.At n), ambient.apply (nextLine.line parameter) = oldLine.line (change.apply parameter))
  (ends : ∀ {n} (parameter : C.At n) (side : Bool),
    (ambientMap old next ambient chosen).value.apply ((nextLine.endpoint side).apply parameter) =
      (oldLine.endpoint side).apply (change.apply parameter))

include ends

/-- The actual next line agrees with the canonical pullback. The
chosen ambient lift identifies the ends over their common bases. -/
theorem named_line_eq :
    StrictSmallDisplayedPaths.namedLine old oldLine change ambient (shape old next oldLine nextLine change ambient whole) chosen =
      nextLine := by
  let form := shape old next oldLine nextLine change ambient whole
  let projection := ambientMap old next ambient chosen
  let lift := ambientLift old next ambient chosen
  let reference := form.path projection lift
  refine line_equal (left := reference) (right := nextLine) (fun _ => rfl) ?_
  intro side
  apply Map.equal_of_apply_eq
  intro n parameter
  apply lift.ext
  · exact (reference.endpoint_at side parameter).trans (nextLine.endpoint_at side parameter).symm
  · exact (form.endpoint_maps projection lift side parameter).trans (ends parameter side).symm

include whole

/-- Equality of the compact families includes the selected Kan
operations. Its hypotheses compare ordinary line and endpoint values. -/
theorem reindex_fibrant :
    (SmallDisplayedPaths.fibrant old oldLine).reindex change = SmallDisplayedPaths.fibrant next nextLine := by
  refine (StrictSmallDisplayedPaths.reindex_named_fibrant old oldLine change ambient
    (shape old next oldLine nextLine change ambient whole) chosen).trans ?_
  exact congrArg (SmallDisplayedPaths.fibrant next) (named_line_eq old next oldLine nextLine change ambient chosen whole ends)

/-- The Russell name of the reindexed compact family is strictly the
precomposition of the original name. -/
theorem reindex_code :
    (SmallDisplayedPaths.fibrant next nextLine).classify =
      change.thenMap (SmallDisplayedPaths.fibrant old oldLine).classify :=
  (congrArg Fibrant.classify (reindex_fibrant old next oldLine nextLine change ambient chosen whole ends)).symm.trans
    (StrictSmallDisplayedPaths.classify_change (SmallDisplayedPaths.fibrant old oldLine) change)

omit whole ends in
/-- Compare two already selected lines in one displayed context. -/
theorem equal {A : Presheaf.{a}}
    (readOld : PathLine A old.family.projection) (readNext : PathLine A next.family.projection)
    (cube : ∀ {n} (entry : A.At n), ambient.apply (readNext.line entry) = readOld.line entry)
    (boundary : ∀ {n} (entry : A.At n) (side : Bool),
      (ambientMap old next ambient chosen).value.apply ((readNext.endpoint side).apply entry) =
        (readOld.endpoint side).apply entry) :
    SmallDisplayedPaths.fibrant old readOld = SmallDisplayedPaths.fibrant next readNext :=
  (SmallDisplayedPaths.fibrant old readOld).reindex_identity.symm.trans
    (reindex_fibrant old next readOld readNext (Map.identityMap A) ambient chosen cube boundary)

end Paths

/-- Classifying a chosen decoded value reads exactly the original
decoded coordinate, with the same universe name. -/
theorem classify_decoded {X : Presheaf.{a}} (code : Map X russellUniverse.{u}) :
    (Russell.classifyTotal (Russell.decodeFibrant code)).value = (Russell.decoded.reindexFamilyMap code).value := by
  apply Map.equal_of_apply_eq
  intro n entry
  have atClassifier := (Russell.classifyTotal (Russell.decodeFibrant code)).over entry
  have atCode := congrArg (fun map => map.apply entry.1) (Russell.classify_decodeFibrant code)
  exact Sigma.ext (atClassifier.trans atCode) (Russell.classifyTotal_value (Russell.decodeFibrant code) entry)

/-- The universal value of a relative decoded member is the actual
read through its original chosen type followed by Russell decoding. -/
theorem classify_relative {Old : Presheaf.{b}} {New : Presheaf.{c}} (code : Map Old russellUniverse.{u})
    (parameters : Map New Old) :
    (Russell.classifyTotal ((Russell.decodeFibrant code).reindex parameters)).value =
      ((Russell.decodeFibrant code).family.reindexFamilyMap parameters).value.thenMap
        (Russell.decoded.reindexFamilyMap code).value := by
  exact (ambient_universal (Russell.decodeFibrant code) ((Russell.decodeFibrant code).reindex parameters)
    parameters rfl).symm.trans
      (congrArg ((Russell.decodeFibrant code).family.reindexFamilyMap parameters).value.thenMap (classify_decoded code))

section EntireProofs

variable {Old : Presheaf.{v}} {New : Presheaf.{w}} {B : Presheaf.{x}} {C : Presheaf.{y}}
  {M : Presheaf.{a}} {N : Presheaf.{b}} {projOld : Map Old M} {projNew : Map New N}
  (oldLine : PathLine B projOld) (nextLine : PathLine C projNew)
  (old : Fibrant.{v,u} Old) (next : Fibrant.{w,u} New)
  (oldEnds : Endpoints oldLine old) (nextEnds : Endpoints nextLine next)
  (proofChange : Map nextLine.displayed.total oldLine.displayed.total) (ambient : Map New Old)
  (chosen : old.reindex ambient = next)
  (whole : ∀ {n} (proof : nextLine.displayed.total.At n),
    ambient.apply proof.2.value = (proofChange.apply proof).2.value)
  (ends : ∀ {n} (proof : nextLine.displayed.total.At n) (side : Bool),
    (ambientMap old next ambient chosen).value.apply ((nextEnds.lift side).apply proof.1) =
      (oldEnds.lift side).apply (proofChange.apply proof).1)

abbrev oldCompact := SmallDisplayedPaths.fibrant old (overLine oldLine old oldEnds)
abbrev nextCompact := SmallDisplayedPaths.fibrant next (overLine nextLine next nextEnds)

include whole ends

/-- Strict reindexing for the dependent predicate over an actual
native proof object, preserving the entire proof coordinate. -/
theorem over_line_reindex :
    (oldCompact oldLine old oldEnds).reindex proofChange = nextCompact nextLine next nextEnds :=
  reindex_fibrant old next (overLine oldLine old oldEnds) (overLine nextLine next nextEnds) proofChange ambient chosen whole ends

variable {A₀ : Presheaf.{c}} {A₁ : Presheaf.{d}}
  (oldRead : Map A₀ oldLine.displayed.total) (nextRead : Map A₁ nextLine.displayed.total)
  (parameters : Map A₁ A₀)
  (commutes : nextRead.thenMap proofChange = parameters.thenMap oldRead)

include commutes in
/-- Reindex an identity predicate along both the parameter map and the
actual read of the proof retained by its dependent declaration. -/
theorem along_reads :
    (((oldCompact oldLine old oldEnds).reindex oldRead).reindex parameters) =
      (nextCompact nextLine next nextEnds).reindex nextRead := by
  refine ((oldCompact oldLine old oldEnds).reindex_compose oldRead parameters).trans ?_
  rw [← commutes, ← (oldCompact oldLine old oldEnds).reindex_compose proofChange nextRead]
  exact congrArg (fun family => family.reindex nextRead)
    (over_line_reindex oldLine nextLine old next oldEnds nextEnds proofChange ambient chosen whole ends)

end EntireProofs

section SelectedProofs

variable {Old : Presheaf.{v}} {New : Presheaf.{w}} {B : Presheaf.{x}} {C : Presheaf.{y}}
  {M : Presheaf.{a}} {N : Presheaf.{b}} {projOld : Map Old M} {projNew : Map New N}
  (oldLine : PathLine B projOld) (nextLine : PathLine C projNew)
  (old : Fibrant.{v,u} Old) (next : Fibrant.{w,u} New)
  (oldEnds : Endpoints oldLine old) (nextEnds : Endpoints nextLine next)
  (ambient : Map New Old) (chosen : old.reindex ambient = next)
  {A₀ : Presheaf.{c}} {A₁ : Presheaf.{d}}
  (oldRead : Map A₀ oldLine.displayed.total) (nextRead : Map A₁ nextLine.displayed.total)
  (parameters : Map A₁ A₀)
  (whole : ∀ {n} (entry : A₁.At n),
    ambient.apply (nextRead.apply entry).2.value = (oldRead.apply (parameters.apply entry)).2.value)
  (ends : ∀ {n} (entry : A₁.At n) (side : Bool),
    (ambientMap old next ambient chosen).value.apply ((nextEnds.lift side).apply (nextRead.apply entry).1) =
      (oldEnds.lift side).apply (oldRead.apply (parameters.apply entry)).1)

include whole ends in
/-- Only the selected proof readings need map to one another. Both
sides classify the strict fibre over those actual native proofs. -/
theorem selected_reindex :
    ((oldCompact oldLine old oldEnds).reindex oldRead).reindex parameters =
      (nextCompact nextLine next nextEnds).reindex nextRead := by
  let previous := overLine oldLine old oldEnds
  let following := overLine nextLine next nextEnds
  refine congrArg (fun family => family.reindex parameters)
    (StrictSmallDisplayedPaths.precompose_fibrant old previous oldRead) |>.trans ?_
  exact (reindex_fibrant old next (previous.precompose oldRead) (following.precompose nextRead)
    parameters ambient chosen whole ends).trans
    (StrictSmallDisplayedPaths.precompose_fibrant next following nextRead).symm

/-- Specialize to two selections in one current displayed context. -/
theorem selected_equal
    {A : Presheaf.{c}} (readOld : Map A oldLine.displayed.total) (readNext : Map A nextLine.displayed.total)
    (cube : ∀ {n} (entry : A.At n), ambient.apply (readNext.apply entry).2.value = (readOld.apply entry).2.value)
    (boundary : ∀ {n} (entry : A.At n) (side : Bool),
      (ambientMap old next ambient chosen).value.apply ((nextEnds.lift side).apply (readNext.apply entry).1) =
        (oldEnds.lift side).apply (readOld.apply entry).1) :
    (oldCompact oldLine old oldEnds).reindex readOld = (nextCompact nextLine next nextEnds).reindex readNext :=
  ((oldCompact oldLine old oldEnds).reindex readOld).reindex_identity.symm.trans
    (selected_reindex oldLine nextLine old next oldEnds nextEnds ambient chosen readOld readNext (Map.identityMap A) cube boundary)


/-- Compare two chosen paths through a shared ambient display when
the actual projection maps point in different directions. -/
theorem equal_via_shared {Shared : Presheaf.{a}} {A : Presheaf.{c}}
    (shared : Fibrant.{a,u} Shared) (toOld : Map Shared Old) (toNext : Map Shared New)
    (sameOld : old.reindex toOld = shared) (sameNext : next.reindex toNext = shared)
    (pathOld : PathLine A old.family.projection) (pathNext : PathLine A next.family.projection)
    (pathShared : PathLine A shared.family.projection)
    (wholeOld : ∀ {n} (entry : A.At n), toOld.apply (pathShared.line entry) = pathOld.line entry)
    (wholeNext : ∀ {n} (entry : A.At n), toNext.apply (pathShared.line entry) = pathNext.line entry)
    (endsOld : ∀ {n} (entry : A.At n) (side : Bool),
      (ambientMap old shared toOld sameOld).value.apply ((pathShared.endpoint side).apply entry) =
        (pathOld.endpoint side).apply entry)
    (endsNext : ∀ {n} (entry : A.At n) (side : Bool),
      (ambientMap next shared toNext sameNext).value.apply ((pathShared.endpoint side).apply entry) =
        (pathNext.endpoint side).apply entry) :
    SmallDisplayedPaths.fibrant old pathOld = SmallDisplayedPaths.fibrant next pathNext :=
  (equal old shared toOld sameOld pathOld pathShared wholeOld endsOld).trans
    (equal next shared toNext sameNext pathNext pathShared wholeNext endsNext).symm


/-- Recover the common line's endpoints using the chosen cartesian
ambient lift. The two original endpoint lifts need only retain the
same complete element in the universal decoded family. -/
theorem equal_via_shared_line {Shared : Presheaf.{a}} {A : Presheaf.{c}}
    (shared : Fibrant.{a,u} Shared) (toOld : Map Shared Old) (toNext : Map Shared New)
    (sameOld : old.reindex toOld = shared) (sameNext : next.reindex toNext = shared)
    (pathOld : PathLine A old.family.projection) (pathNext : PathLine A next.family.projection)
    (cube : ∀ {n : Nat}, A.At n → Shared.At (n+1))
    (natural : ∀ {n k : Nat} (entry : A.At n) (sub : BoundSides.CubeSub n k),
      Shared.restrict (cube entry) sub.lift = cube (A.restrict entry sub))
    (wholeOld : ∀ {n} (entry : A.At n), toOld.apply (cube entry) = pathOld.line entry)
    (wholeNext : ∀ {n} (entry : A.At n), toNext.apply (cube entry) = pathNext.line entry)
    (ends : ∀ {n} (entry : A.At n) (side : Bool),
      (Russell.classifyTotal old).value.apply ((pathOld.endpoint side).apply entry) =
        (Russell.classifyTotal next).value.apply ((pathNext.endpoint side).apply entry)) :
    SmallDisplayedPaths.fibrant old pathOld = SmallDisplayedPaths.fibrant next pathNext := by
  let shape : PathLine.LinePull pathOld (Map.identityMap A) toOld := ⟨cube, natural, wholeOld⟩
  let common := StrictSmallDisplayedPaths.namedLine old pathOld (Map.identityMap A) toOld shape sameOld
  have firstEnd {n : Nat} (entry : A.At n) (side : Bool) :
      (ambientMap old shared toOld sameOld).value.apply ((common.endpoint side).apply entry) =
        (pathOld.endpoint side).apply entry :=
    shape.endpoint_maps (ambientMap old shared toOld sameOld) (ambientLift old shared toOld sameOld) side entry
  refine equal_via_shared old next shared toOld toNext sameOld sameNext pathOld pathNext common
    wholeOld wholeNext firstEnd ?_
  intro n entry side
  let value := (common.endpoint side).apply entry
  let after := (pathNext.endpoint side).apply entry
  apply ambient_value_at next shared toNext sameNext value after
  · exact (congrArg toNext.apply (common.endpoint_at side entry)).trans
      ((toNext.natural (cube entry) (BoundSides.CubeSub.close side)).symm.trans
        ((congrArg (fun name => New.restrict name (BoundSides.CubeSub.close side)) (wholeNext entry)).trans
          (pathNext.endpoint_at side entry).symm))
  · exact (congrArg (fun read => read.apply value) (ambient_universal old shared toOld sameOld)).symm.trans
      ((congrArg (Russell.classifyTotal old).value.apply (firstEnd entry side)).trans (ends entry side))

end SelectedProofs


section SharedCubes

variable {Old : Presheaf.{v}} {Next : Presheaf.{w}} {Shared : Presheaf.{a}} {A : Presheaf.{c}}
  (old : Fibrant.{v,u} Old) (next : Fibrant.{w,u} Next) (shared : Fibrant.{a,u} Shared)
  (toOld : Map Shared Old) (toNext : Map Shared Next)
  (sameOld : old.reindex toOld = shared) (sameNext : next.reindex toNext = shared)
  (site : ∀ {n : Nat}, A.At n → Shared.At (n+1))
  (before : ∀ {n : Nat}, A.At n → old.family.total.At (n+1))
  (after : ∀ {n : Nat}, A.At n → next.family.total.At (n+1))

/-- A natural cube in the common ambient whose two projections are
the independently selected whole cubes. -/
structure SharedCubes where
  value : ∀ {n : Nat}, A.At n → shared.family.total.At (n+1)
  natural : ∀ {n k : Nat} (entry : A.At n) (sub : CubeSub n k),
    shared.family.total.restrict (value entry) sub.lift = value (A.restrict entry sub)
  projects : ∀ {n} (entry : A.At n), shared.family.projection.apply (value entry) = site entry
  beforeAt : ∀ {n} (entry : A.At n), (ambientMap old shared toOld sameOld).value.apply (value entry) = before entry
  afterAt : ∀ {n} (entry : A.At n), (ambientMap next shared toNext sameNext).value.apply (value entry) = after entry

/-- Lift one selected cube over the common parameter line. Equality
of the original universal members proves its other projection. -/
def sharedCubes
    (siteNatural : ∀ {n k : Nat} (entry : A.At n) (sub : CubeSub n k),
      Shared.restrict (site entry) sub.lift = site (A.restrict entry sub))
    (afterNatural : ∀ {n k : Nat} (entry : A.At n) (sub : CubeSub n k),
      next.family.total.restrict (after entry) sub.lift = after (A.restrict entry sub))
    (beforeOver : ∀ {n} (entry : A.At n), old.family.projection.apply (before entry) = toOld.apply (site entry))
    (afterOver : ∀ {n} (entry : A.At n), next.family.projection.apply (after entry) = toNext.apply (site entry))
    (values : ∀ {n} (entry : A.At n),
      (Russell.classifyTotal next).value.apply (after entry) = (Russell.classifyTotal old).value.apply (before entry)) :
    SharedCubes old next shared toOld toNext sameOld sameNext site before after := by
  let lift := ambientLift next shared toNext sameNext
  let cube {n : Nat} (entry : A.At n) := lift.lift (site entry) (after entry) (afterOver entry)
  have projects {n : Nat} (entry : A.At n) : shared.family.projection.apply (cube entry) = site entry :=
    lift.lift_parameter (site entry) (after entry) (afterOver entry)
  have nextAt {n : Nat} (entry : A.At n) :
      (ambientMap next shared toNext sameNext).value.apply (cube entry) = after entry :=
    lift.lift_value (site entry) (after entry) (afterOver entry)
  refine ⟨cube, ?_, projects, ?_, nextAt⟩
  · intro n k entry sub
    apply lift.ext
    · exact (shared.family.projection.natural (cube entry) sub.lift).symm.trans
        ((congrArg (fun x => Shared.restrict x sub.lift) (projects entry)).trans
          ((siteNatural entry sub).trans (projects (A.restrict entry sub)).symm))
    · let projection := (ambientMap next shared toNext sameNext).value
      exact (projection.natural (cube entry) sub.lift).symm.trans
        ((congrArg (fun x => next.family.total.restrict x sub.lift) (nextAt entry)).trans
          ((afterNatural entry sub).trans (nextAt (A.restrict entry sub)).symm))
  · intro n entry
    apply ambient_value_at old shared toOld sameOld (cube entry) (before entry)
    · exact (congrArg toOld.apply (projects entry)).trans (beforeOver entry).symm
    · exact (congrArg (fun read => read.apply (cube entry)) (ambient_universal next shared toNext sameNext)).symm.trans
        ((congrArg (Russell.classifyTotal next).value.apply (nextAt entry)).trans (values entry))

end SharedCubes

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPathOverChange
