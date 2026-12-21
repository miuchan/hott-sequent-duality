import CubicalSignatureCodeIdentityMapComposition
import CubicalSignatureParameterizedMapWhiskering
import CubicalSignatureMapCoherencePrefix
import CubicalSignatureCodeIdentityMapHomotopies

namespace NatCubical.Glue.Sections.SignatureCodeIdentityMapCubes

open BoundSides (CubeSub)
open SquareAxes (closeJ swapFresh swap_close swap_close_lift)
open SignatureNativeAlgebraMaps (IdentityField)
open RelativeMapHomotopy (FixedSquare)
open SignatureAlgebraMapCubes (At asParamRelative readLine readLine_end nameSquare relativeJoin namedConcat
  concatenate concatenate_left concatenate_right concatenate_congr concatLine_congr thenMap
  whiskerBefore whiskerAfter whiskerBefore_end whiskerAfter_end whiskerBefore_concatenate
  whiskerAfterComparison whiskerAfterComparison_zero whiskerAfterComparison_one whiskerAfterComparison_fixed
  whiskerAfter_restrict whiskerAfterComparison_restrict prefixCoherence prefixCoherence_end prefixCoherence_restrict
  prefixCoherence_congr restrict_compose readLine_restrict ParamLine WhiskeringSquare time)

universe u

variable {source middle last target : IdentityField.{u}} {move : Map source.base middle.base}
  {step : Map middle.base last.base} {finish : Map last.base target.base} {rank : Nat}
  (first : Square (source := source) (target := middle) move rank)
  (next : Square (source := middle) (target := last) step rank)
  (final : Square (source := last) (target := target) finish rank)

set_option hygiene false in
local notation "MapCube" => At (source := source.endpoint false) (target := target.endpoint true) ((move.thenMap step).thenMap finish)

set_option hygiene false in
local notation "face" => SignatureAlgebraMapCubes.restrict

private def p : MapCube (rank+1) := firstPath (compose first next) final
private def q : MapCube (rank+1) := whiskerAfter (firstPath first next) final.upper
private def r : MapCube (rank+1) := whiskerAfter (nextPath first next) final.upper

private theorem joinsPQ : face (p first next final) (CubeSub.close true : CubeSub (rank+1) rank) =
    face (q first next final) (CubeSub.close false) :=
  (whiskerBefore_end first.lower (firstPath next final) true).trans
    ((congrArg (thenMap first.lower) (pathsJoin next final)).trans
      (whiskerBefore_end first.lower (nextPath next final) false).symm)

private theorem joinsQR : face (q first next final) (CubeSub.close true : CubeSub (rank+1) rank) =
    face (r first next final) (CubeSub.close false) :=
  (whiskerAfter_end (firstPath first next) final.upper true).trans
    ((congrArg (fun path => thenMap path final.upper) (pathsJoin first next)).trans
      (whiskerAfter_end (nextPath first next) final.upper false).symm)

private theorem joinsP_QR : face (p first next final) (CubeSub.close true : CubeSub (rank+1) rank) =
    face (concatenate (q first next final) (r first next final) (joinsQR first next final)) (CubeSub.close false) :=
  (joinsPQ first next final).trans (concatenate_left _ _ _).symm

private theorem joinsPQ_R : face (concatenate (p first next final) (q first next final) (joinsPQ first next final))
      (CubeSub.close true : CubeSub (rank+1) rank) = face (r first next final) (CubeSub.close false) :=
  (concatenate_right _ _ _).trans (joinsQR first next final)

private theorem rightPath : (compose first (compose next final)).path =
    concatenate (concatenate (p first next final) (q first next final) (joinsPQ first next final))
      (r first next final) (joinsPQ_R first next final) :=
  concatenate_congr (whiskerBefore_concatenate first.lower (firstPath next final) (nextPath next final)
    (pathsJoin next final) (joinsPQ first next final)) rfl
    (pathsJoin first (compose next final)) (joinsPQ_R first next final)

private def start : MapCube rank := face (p first next final) (CubeSub.close false : CubeSub (rank+1) rank)
private def stop : MapCube rank := face (r first next final) (CubeSub.close true : CubeSub (rank+1) rank)

private def suffixComparison :
    FixedSquare (asParamRelative (face (q first next final) (CubeSub.close false : CubeSub (rank+1) rank)))
      (asParamRelative (stop first next final)) where
  coherence := whiskerAfterComparison (firstPath first next) (nextPath first next) (pathsJoin first next) final.upper
  fixed point side := by
    have fixed := whiskerAfterComparison_fixed (firstPath first next) (nextPath first next) (pathsJoin first next) final.upper side point
    cases side
    · exact fixed.trans (congrArg (fun map => (target.endpoint true).family.family.total.restrict (map.value.apply point) CubeSub.weaken)
        (readLine_end (q first next final) false))
    · exact fixed.trans (congrArg (fun map => (target.endpoint true).family.family.total.restrict (map.value.apply point) CubeSub.weaken)
        (readLine_end (r first next final) true))

private def changeComposition : FixedSquare (asParamRelative (start first next final)) (asParamRelative (stop first next final)) :=
  prefixCoherence (p first next final) (suffixComparison first next final) (joinsPQ first next final)

private theorem changeComposition_zero : (changeComposition first next final).atEnd false =
    readLine (concatenate (p first next final) (concatenate (q first next final) (r first next final) (joinsQR first next final))
      (joinsP_QR first next final)) :=
  prefixCoherence_end (p first next final) (suffixComparison first next final) (joinsPQ first next final) false _
    (whiskerAfterComparison_zero (firstPath first next) (nextPath first next) (pathsJoin first next) final.upper
      (joinsQR first next final)) (joinsP_QR first next final)

private theorem changeComposition_one : (changeComposition first next final).atEnd true =
    readLine (compose (compose first next) final).path :=
  prefixCoherence_end (p first next final) (suffixComparison first next final) (joinsPQ first next final) true _
    (whiskerAfterComparison_one (firstPath first next) (nextPath first next) (pathsJoin first next) final.upper)
    (pathsJoin (compose first next) final)

private def pathAssociator : FixedSquare (asParamRelative (start first next final)) (asParamRelative (stop first next final)) where
  coherence := RelativeMapHomotopy.associator (target.endpoint true).family.kan
    (readLine (p first next final)) (readLine (q first next final)) (relativeJoin _ _ (joinsPQ first next final))
    (readLine (r first next final)) (relativeJoin _ _ (joinsQR first next final))
  fixed point side := by
    have fixed := RelativeMapHomotopy.associator_fixed (target.endpoint true).family.kan
      (readLine (p first next final)) (readLine (q first next final)) (relativeJoin _ _ (joinsPQ first next final))
      (readLine (r first next final)) (relativeJoin _ _ (joinsQR first next final)) side point
    cases side
    · exact fixed.trans (congrArg (fun map => (target.endpoint true).family.family.total.restrict (map.value.apply point) CubeSub.weaken)
        (readLine_end (p first next final) false))
    · exact fixed.trans (congrArg (fun map => (target.endpoint true).family.family.total.restrict (map.value.apply point) CubeSub.weaken)
        (readLine_end (r first next final) true))

private theorem pathAssociator_zero : (pathAssociator first next final).atEnd false =
    (changeComposition first next final).atEnd false := by
  let left := p first next final
  let middle := q first next final
  let right := r first next final
  let join := joinsPQ first next final
  let nextJoin := joinsQR first next final
  let tail := concatenate middle right nextJoin
  let allJoin := joinsP_QR first next final
  refine (RelativeMapHomotopy.associator_end (target.endpoint true).family.kan (readLine left)
    (readLine middle) (relativeJoin left middle join) (readLine right) (relativeJoin middle right nextJoin) false).trans ?_
  refine (concatLine_congr (first := readLine left) (first' := readLine left) rfl
    (namedConcat middle right nextJoin).symm
    ((relativeJoin _ _ join).trans (RelativeMapHomotopy.concatenate_left _ _ _ _).symm)
    (relativeJoin left tail allJoin)).trans ?_
  exact (namedConcat left tail allJoin).symm.trans (changeComposition_zero first next final).symm

private theorem pathAssociator_one : (pathAssociator first next final).atEnd true =
    readLine (compose first (compose next final)).path := by
  let left := p first next final
  let middle := q first next final
  let right := r first next final
  let join := joinsPQ first next final
  let nextJoin := joinsQR first next final
  let leading := concatenate left middle join
  let allJoin := joinsPQ_R first next final
  refine (RelativeMapHomotopy.associator_end (target.endpoint true).family.kan (readLine left)
    (readLine middle) (relativeJoin left middle join) (readLine right) (relativeJoin middle right nextJoin) true).trans ?_
  refine (concatLine_congr (next := readLine right) (next' := readLine right)
    (namedConcat left middle join).symm rfl
    ((RelativeMapHomotopy.concatenate_right _ _ _ _).trans (relativeJoin _ _ nextJoin))
    (relativeJoin leading right allJoin)).trans ?_
  exact (namedConcat leading right allJoin).symm.trans (congrArg readLine (rightPath first next final).symm)

/-- Rebracket three code-identity maps through a relative square with both
    underlying transport endpoints held fixed. -/
def associativitySquare : FixedSquare (asParamRelative (start first next final)) (asParamRelative (stop first next final)) :=
  FixedSquare.concatenate (target.endpoint true).family.kan (changeComposition first next final).reverse
    (pathAssociator first next final)
    ((FixedSquare.reverse_end (changeComposition first next final) true).trans (pathAssociator_zero first next final).symm)

theorem associativitySquare_left : (associativitySquare first next final).atEnd false =
    readLine (compose (compose first next) final).path :=
  (FixedSquare.concatenate_left _ _ _ _).trans ((FixedSquare.reverse_end (changeComposition first next final) false).trans
    (changeComposition_one first next final))

theorem associativitySquare_right : (associativitySquare first next final).atEnd true =
    readLine (compose first (compose next final)).path :=
  (FixedSquare.concatenate_right _ _ _ _).trans (pathAssociator_one first next final)

private theorem start_ref : face (compose (compose first next) final).path (CubeSub.close false : CubeSub (rank+1) rank) =
    start first next final :=
  concatenate_left (firstPath (compose first next) final) (nextPath (compose first next) final) (pathsJoin (compose first next) final)

private theorem stop_ref : face (compose (compose first next) final).path (CubeSub.close true : CubeSub (rank+1) rank) =
    stop first next final :=
  (concatenate_right (firstPath (compose first next) final) (nextPath (compose first next) final)
    (pathsJoin (compose first next) final)).trans
    ((whiskerAfter_end (concatenate (firstPath first next) (nextPath first next) (pathsJoin first next)) final.upper true).trans
      ((congrArg (fun value => thenMap value final.upper)
        (concatenate_right (firstPath first next) (nextPath first next) (pathsJoin first next))).trans
          (whiskerAfter_end (nextPath first next) final.upper true).symm))

private def changeAtReference :
    FixedSquare (asParamRelative (face (compose (compose first next) final).path
      (CubeSub.close false : CubeSub (rank+1) rank)))
      (asParamRelative (face (compose (compose first next) final).path (CubeSub.close true : CubeSub (rank+1) rank))) where
  coherence := (associativitySquare first next final).coherence
  fixed point side := by
    have fixed := (associativitySquare first next final).fixed point side
    cases side
    · exact fixed.trans (congrArg (fun cube => (target.endpoint true).family.family.total.restrict (cube.value.apply point) CubeSub.weaken)
        (start_ref first next final).symm)
    · exact fixed.trans (congrArg (fun cube => (target.endpoint true).family.family.total.restrict (cube.value.apply point) CubeSub.weaken)
        (stop_ref first next final).symm)

/-- The rebracketing is itself a cube in the original presheaf of code-identity comparisons. -/
def associativity (first : Square (source := source) (target := middle) move rank)
    (next : Square (source := middle) (target := last) step rank)
    (final : Square (source := last) (target := target) finish rank) :
    Square (source := source) (target := target) ((move.thenMap step).thenMap finish) (rank+1) :=
  fromFixedSquare (compose (compose first next) final) (changeAtReference first next final)

theorem associativity_left :
    restrict (associativity first next final) (CubeSub.close false : CubeSub (rank+1) rank) =
      compose (compose first next) final :=
  fromFixedSquare_end _ _ false _ rfl rfl (associativitySquare_left first next final)

theorem associativity_right :
    restrict (associativity first next final) (CubeSub.close true : CubeSub (rank+1) rank) =
      compose first (compose next final) :=
  fromFixedSquare_end _ _ true _ rfl rfl (associativitySquare_right first next final)

section ExteriorRestriction

variable {degree : Nat} (sub : CubeSub rank degree)

set_option hygiene false in
local notation "clock" => time (source.endpoint false).family.family.total sub

private theorem face_restrict (cube : MapCube (rank+1)) (side : Bool) :
    face (face cube sub.lift) (CubeSub.close side : CubeSub (degree+1) degree) =
      face (face cube (CubeSub.close side : CubeSub (rank+1) rank)) sub :=
  (restrict_compose cube _ _).trans ((congrArg (face cube) (CubeSub.lift_close sub side)).trans
    (restrict_compose cube _ _).symm)

private theorem p_restrict : face (p first next final) sub.lift =
    p (restrict first sub) (restrict next sub) (restrict final sub) :=
  (firstPath_restrict (compose first next) final sub).trans
    (congrArg (fun initial => firstPath initial (restrict final sub)) (compose_restrict first next sub))

private theorem q_restrict : face (q first next final) sub.lift =
    q (restrict first sub) (restrict next sub) (restrict final sub) :=
  (whiskerAfter_restrict (firstPath first next) final.upper sub).trans
    (congrArg (fun value => whiskerAfter value (face final.upper sub)) (firstPath_restrict first next sub))

private theorem r_restrict : face (r first next final) sub.lift =
    r (restrict first sub) (restrict next sub) (restrict final sub) :=
  (whiskerAfter_restrict (nextPath first next) final.upper sub).trans
    (congrArg (fun value => whiskerAfter value (face final.upper sub)) (nextPath_restrict first next sub))

private theorem start_restrict : face (start first next final) sub =
    start (restrict first sub) (restrict next sub) (restrict final sub) :=
  (face_restrict sub (p first next final) false).symm.trans
    (congrArg (fun value => face value (CubeSub.close false)) (p_restrict first next final sub))

private theorem stop_restrict : face (stop first next final) sub =
    stop (restrict first sub) (restrict next sub) (restrict final sub) :=
  (face_restrict sub (r first next final) true).symm.trans
    (congrArg (fun value => face value (CubeSub.close true)) (r_restrict first next final sub))

private theorem suffixComparison_restrict : (suffixComparison first next final).coherence.precompose clock =
    (suffixComparison (restrict first sub) (restrict next sub) (restrict final sub)).coherence := by
  have left := firstPath_restrict first next sub
  have right := nextPath_restrict first next sub
  have arriving : face (face (firstPath first next) sub.lift) (CubeSub.close true : CubeSub (degree+1) degree) =
      face (face (nextPath first next) sub.lift) (CubeSub.close false) :=
    (congrArg (fun value => face value (CubeSub.close true)) left).trans
      ((pathsJoin (restrict first sub) (restrict next sub)).trans
        (congrArg (fun value => face value (CubeSub.close false)) right).symm)
  refine (whiskerAfterComparison_restrict (firstPath first next) (nextPath first next)
    (pathsJoin first next) final.upper sub arriving).trans ?_
  generalize storedLeft : face (firstPath first next) sub.lift = stored at *
  generalize storedRight : face (nextPath first next) sub.lift = continued at *
  cases left
  cases right
  rfl

private theorem changeComposition_restrict : (changeComposition first next final).coherence.precompose clock =
    (changeComposition (restrict first sub) (restrict next sub) (restrict final sub)).coherence := by
  have leading := p_restrict first next final sub
  have lower : face (face (q first next final) (CubeSub.close false : CubeSub (rank+1) rank)) sub =
      face (q (restrict first sub) (restrict next sub) (restrict final sub)) (CubeSub.close false : CubeSub (degree+1) degree) :=
    (face_restrict sub (q first next final) false).symm.trans
      (congrArg (fun value => face value (CubeSub.close false)) (q_restrict first next final sub))
  have movedJoin : face (face (p first next final) sub.lift) (CubeSub.close true : CubeSub (degree+1) degree) =
      face (face (q first next final) (CubeSub.close false : CubeSub (rank+1) rank)) sub :=
    (face_restrict sub (p first next final) true).trans
      (congrArg (fun value => face value sub) (joinsPQ first next final))
  exact (prefixCoherence_restrict (p first next final) (suffixComparison first next final)
    (joinsPQ first next final) sub movedJoin).trans
      (prefixCoherence_congr _ _ movedJoin _ (joinsPQ (restrict first sub) (restrict next sub) (restrict final sub))
        leading lower (stop_restrict first next final sub) (suffixComparison_restrict first next final sub))

private theorem threePaths_congr
    {a b c a' b' c' : ParamLine (source := source.endpoint false) (target := target.endpoint true)
      ((move.thenMap step).thenMap finish) degree}
    (aEq : a = a') (bEq : b = b') (cEq : c = c')
    (ab : a.atEnd true = b.atEnd false) (bc : b.atEnd true = c.atEnd false)
    (ab' : a'.atEnd true = b'.atEnd false) (bc' : b'.atEnd true = c'.atEnd false) :
    RelativeMapHomotopy.associator (target.endpoint true).family.kan a b ab c bc =
      RelativeMapHomotopy.associator (target.endpoint true).family.kan a' b' ab' c' bc' := by
  cases aEq
  cases bEq
  cases cEq
  rfl

private theorem pathAssociator_restrict : (pathAssociator first next final).coherence.precompose clock =
    (pathAssociator (restrict first sub) (restrict next sub) (restrict final sub)).coherence := by
  refine (RelativeMapHomotopy.associator_precompose (target.endpoint true).family.kan (readLine (p first next final))
    (readLine (q first next final)) (relativeJoin _ _ (joinsPQ first next final))
    (readLine (r first next final)) (relativeJoin _ _ (joinsQR first next final)) clock).trans ?_
  have firstPathEq := (readLine_restrict (p first next final) sub).symm.trans
    (congrArg readLine (p_restrict first next final sub))
  have secondPathEq := (readLine_restrict (q first next final) sub).symm.trans
    (congrArg readLine (q_restrict first next final sub))
  have thirdPathEq := (readLine_restrict (r first next final) sub).symm.trans
    (congrArg readLine (r_restrict first next final sub))
  exact threePaths_congr firstPathEq secondPathEq thirdPathEq
    (congrArg (RelativeMapHomotopy.precomposeEnd clock) (relativeJoin _ _ (joinsPQ first next final)))
    (congrArg (RelativeMapHomotopy.precomposeEnd clock) (relativeJoin _ _ (joinsQR first next final)))
    (relativeJoin _ _ (joinsPQ (restrict first sub) (restrict next sub) (restrict final sub)))
    (relativeJoin _ _ (joinsQR (restrict first sub) (restrict next sub) (restrict final sub)))

private theorem fixedSquare_ext {A B : Presheaf.{u+1}} {C : Presheaf.{u+1}} {a : Map A C} {b : Map B C}
    {low high : FamilyMap a b (Map.identityMap C)} {first next : FixedSquare low high}
    (actual : first.coherence = next.coherence) : first = next := by
  cases first
  cases next
  cases actual
  rfl

private theorem reversal_congr {low high low' high' : MapCube degree}
    (before : FixedSquare (asParamRelative low) (asParamRelative high))
    (after : FixedSquare (asParamRelative low') (asParamRelative high'))
    (ends : low = low') (endHigh : high = high') (actual : before.coherence = after.coherence) :
    before.reverse.coherence = after.reverse.coherence := by
  cases ends
  cases endHigh
  cases fixedSquare_ext actual
  rfl

private theorem concatenateFixed_congr {low high low' high' : MapCube degree}
    {a b : FixedSquare (asParamRelative low) (asParamRelative high)}
    {a' b' : FixedSquare (asParamRelative low') (asParamRelative high')}
    (lo : low = low') (hi : high = high') (aEq : a.coherence = a'.coherence) (bEq : b.coherence = b'.coherence)
    (joins : a.atEnd true = b.atEnd false) (joins' : a'.atEnd true = b'.atEnd false) :
    (FixedSquare.concatenate (target.endpoint true).family.kan a b joins).coherence =
      (FixedSquare.concatenate (target.endpoint true).family.kan a' b' joins').coherence := by
  cases lo
  cases hi
  cases fixedSquare_ext aEq
  cases fixedSquare_ext bEq
  rfl

private theorem associativitySquare_restrict : (associativitySquare first next final).coherence.precompose clock =
    (associativitySquare (restrict first sub) (restrict next sub) (restrict final sub)).coherence := by
  let fixedFirst := changeComposition first next final
  let fixedNext := pathAssociator first next final
  let join := (FixedSquare.reverse_end fixedFirst true).trans (pathAssociator_zero first next final).symm
  let movedFirst := changeComposition (restrict first sub) (restrict next sub) (restrict final sub)
  let movedNext := pathAssociator (restrict first sub) (restrict next sub) (restrict final sub)
  let movedJoin := (FixedSquare.reverse_end movedFirst true).trans
    (pathAssociator_zero (restrict first sub) (restrict next sub) (restrict final sub)).symm
  have lo := start_restrict first next final sub
  have hi := stop_restrict first next final sub
  have movedBack : (fixedFirst.reverse.precompose clock).coherence = movedFirst.reverse.coherence :=
    reversal_congr (low := face (start first next final) sub) (high := face (stop first next final) sub)
      (fixedFirst.precompose clock) movedFirst lo hi (changeComposition_restrict first next final sub)
  refine (congrArg FixedSquare.coherence
    (FixedSquare.concatenate_precompose clock (target.endpoint true).family.kan fixedFirst.reverse fixedNext join)).trans ?_
  exact concatenateFixed_congr (low := face (start first next final) sub) (high := face (stop first next final) sub)
    (low' := start (restrict first sub) (restrict next sub) (restrict final sub))
    (high' := stop (restrict first sub) (restrict next sub) (restrict final sub))
    (a := fixedFirst.reverse.precompose clock) (b := fixedNext.precompose clock) (a' := movedFirst.reverse) (b' := movedNext)
    lo hi movedBack (pathAssociator_restrict first next final sub)
    (congrArg (RelativeMapHomotopy.precompose clock) join) movedJoin

theorem associativity_restrict :
    restrict (associativity first next final) sub.lift =
      associativity (restrict first sub) (restrict next sub) (restrict final sub) := by
  let reference := compose (compose first next) final
  let moved := compose (compose (restrict first sub) (restrict next sub)) (restrict final sub)
  have referenceChange : restrict reference sub = moved :=
    (compose_restrict (compose first next) final sub).trans
      (congrArg (fun initial => compose initial (restrict final sub)) (compose_restrict first next sub))
  exact fromFixedSquare_restrict_to reference (changeAtReference first next final) sub moved referenceChange
    (changeAtReference (restrict first sub) (restrict next sub) (restrict final sub))
    (associativitySquare_restrict first next final sub)

end ExteriorRestriction

end NatCubical.Glue.Sections.SignatureCodeIdentityMapCubes
