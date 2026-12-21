import CubicalSignatureNativeTorusExplicitFreeComparison

namespace NatCubical.Glue.Sections.SignatureNativeTorusDeclaredRelationCoherence

open BoundSides (CubeSub)
open SquareAxes (swapFresh swap_close swap_close_lift swap_lift_lift closeJ dropBoth)
open SignatureIdentityCompiler (Context)
open SignatureNativeTorusCells (BasedSquare CompositeFiller)
open SignatureNativeTorusCheckedFillers (data filler loopsAt ambient)
open SignatureNativeTorusSquareDecode (readLoop)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureNativePointedChoiceFilling (Cube restrict)
open SignatureNativeTorusSquareCubeChart (nameBlock nameBlock_mk readBlock nameBlock_readBlock)
open SignatureNativeTorusJComposition (Site Arrow Filled Request request selected upper upper_named)
open SignatureNativeTorusExplicitHornComparison (bridge explicit uniform)
open SignatureNativeTorusExplicitFreeComparison (freeBridge freeBridge_fixed_emitted freeBridge_choice_original
  freeBridge_choice_uniform freeBridge_natural)

universe u

noncomputable section

private theorem clockRead_end {E : Context.{u}} {d : Nat} (cube : Cube Clock.{u} E d) (side : Bool) :
    E.restrict (readBlock E (n := 1) (d := d) cube) (CubeSub.close side) =
      cube.apply (⟨RelativeMapHomotopy.endPosition side⟩, genericCube d) := by
  let value := readBlock E (n := 1) (d := d) cube
  let endName : CubeSub 1 d := fun _ => if side then .top else .bottom
  have factor : SignatureNativeUniverseCotensors.join endName (CubeSub.identity : CubeSub d d) =
      CubeSub.close side := by
    funext index
    cases side <;> exact Fin.cases rfl (fun _ => rfl) index
  have named := nameBlock_mk E (n := 1) (d := d) value endName CubeSub.identity
  exact ((congrArg (E.restrict value) factor).symm.trans named.symm).trans
    (congrArg (fun map => map.apply (⟨RelativeMapHomotopy.endPosition side⟩, genericCube d))
      (nameBlock_readBlock E (n := 1) (d := d) cube))

variable {S : Context.{u}}

private def recordedSide {d : Nat} (site : Site S) (horn : (Request site).At d) (side : Bool) :
    (data site.reader).total.At d :=
  (restrict horn.val.2.val.2 (CubeSub.close true)).apply
    (⟨⟨RelativeMapHomotopy.endPosition side⟩, (clockGuard_iff.{u} _).mpr ⟨side, rfl⟩⟩, genericCube d)

private theorem read_side {d : Nat} (site : Site S) (filled : (Filled site).At d) (side : Bool) :
    (data site.reader).total.restrict (upper site filled) (CubeSub.close side) =
      recordedSide site ((SignatureNativeTorusJComposition.read site).apply filled) side :=
  clockRead_end (restrict filled (CubeSub.close true)) side

private def recordedBase {d : Nat} (site : Site S) (horn : (Request site).At d) :
    site.scope.total.At (d+1) :=
  readBlock site.scope.total (n := 1) (d := d) (restrict horn.val.2.val.1 (CubeSub.close true))

private theorem read_base {d : Nat} (site : Site S) (filled : (Filled site).At d) :
    (data site.reader).over.apply (upper site filled) =
      recordedBase site ((SignatureNativeTorusJComposition.read site).apply filled) :=
  rfl

private theorem original_j {d : Nat} (site : Site S) (order side : Bool) (point : S.At d) :
    (data site.reader).total.restrict (upper site ((selected site order).apply point)) (CubeSub.close side) =
      (data site.reader).point.apply (site.parameter.apply point) := by
  let chosen := filler site.reader order (site.parameter.apply point)
  refine (congrArg (fun value => (data site.reader).total.restrict value (CubeSub.close side))
    (upper_named site chosen.value)).trans ?_
  refine (Box.end_restrict (context := (data site.reader).total) chosen.value (CubeSub.close side) true).trans ?_
  have names := congrArg (fun item => (data site.reader).total.restrict item (CubeSub.close true)) (chosen.sides side)
  cases side
  · exact names.trans (restrict_weaken_close (data site.reader).total _ true)
  · exact names.trans ((loopsAt site.reader order (site.parameter.apply point)).nextEnd true)

private theorem original_base {d : Nat} (site : Site S) (order : Bool) (point : S.At d) :
    (data site.reader).over.apply (upper site ((selected site order).apply point)) =
      site.scope.total.restrict (site.parameter.apply point) CubeSub.weaken := by
  let chosen := filler site.reader order (site.parameter.apply point)
  exact (congrArg (data site.reader).over.apply (upper_named site chosen.value)).trans
    (((data site.reader).over.natural chosen.value (CubeSub.close true)).symm.trans
      ((congrArg (fun cube => site.scope.total.restrict cube (CubeSub.close true)) chosen.atBase).trans
        (site.scope.total.compose (site.parameter.apply point) (dropBoth d) (CubeSub.close true))))

/-- The two based sides can be read from the original horn alone. -/
theorem upper_side_of_request {d : Nat} (site : Site S) (order side : Bool) (point : S.At d)
    (filled : (Filled site).At d) (held : (SignatureNativeTorusJComposition.read site).apply filled =
      (request site order).apply point) :
    (data site.reader).total.restrict (upper site filled) (CubeSub.close side) =
      (data site.reader).point.apply (site.parameter.apply point) :=
  (read_side site filled side).trans ((congrArg (fun horn => recordedSide site horn side) held).trans
    ((read_side site ((selected site order).apply point) side).symm.trans (original_j site order side point)))

/-- The original horn also determines the entire base of its free face. -/
theorem upper_base_of_request {d : Nat} (site : Site S) (order : Bool) (point : S.At d)
    (filled : (Filled site).At d) (held : (SignatureNativeTorusJComposition.read site).apply filled =
      (request site order).apply point) :
    (data site.reader).over.apply (upper site filled) =
      site.scope.total.restrict (site.parameter.apply point) CubeSub.weaken :=
  (read_base site filled).trans ((congrArg (recordedBase site) held).trans
    ((read_base site ((selected site order).apply point)).symm.trans (original_base site order point)))

variable {first last : Site S} (f : Arrow first last)

private abbrev forgetTime (d : Nat) : CubeSub d ((d+1)+1) := CubeSub.weaken.thenDo CubeSub.weaken.lift

private theorem horn_atTime {d : Nat} (order : Bool) (point : S.At d) :
    (SignatureNativeTorusJComposition.read last).apply ((bridge f order).line point) =
      (request last order).apply (S.restrict point (forgetTime d)) := by
  have named := congrArg (fun cube => cube.named) ((bridge f order).lineAt point)
  change (SignatureNativeTorusJComposition.read last).apply ((bridge f order).line point) =
      (Request last).restrict ((SignatureNativeTorusJComposition.read last).apply ((explicit f order).line point)) CubeSub.weaken.lift at named
  exact named.trans
    ((congrArg (fun cube => (Request last).restrict cube CubeSub.weaken.lift) ((explicit f order).lineAt point)).trans
      (((Request last).compose ((request last order).apply point) CubeSub.weaken CubeSub.weaken.lift).trans
        ((request last order).natural point (forgetTime d))))

private theorem fixed_point {d : Nat} (order side : Bool) (point : S.At d) :
    (data last.reader).total.restrict (freeBridge f order point) (CubeSub.close side) =
      (data last.reader).total.restrict ((data last.reader).point.apply (last.parameter.apply point)) (forgetTime d) := by
  exact (upper_side_of_request last order side (S.restrict point (forgetTime d)) ((bridge f order).line point)
    (horn_atTime f order point)).trans
    (((congrArg (data last.reader).point.apply (last.parameter.natural point (forgetTime d))).symm).trans
      ((data last.reader).point.natural (last.parameter.apply point) (forgetTime d)).symm)

private theorem fixed_base {d : Nat} (order : Bool) (point : S.At d) :
    (data last.reader).over.apply (freeBridge f order point) =
      last.scope.total.restrict (last.parameter.apply point) ((forgetTime d).thenDo CubeSub.weaken) := by
  exact (upper_base_of_request last order (S.restrict point (forgetTime d)) ((bridge f order).line point)
    (horn_atTime f order point)).trans
    ((congrArg (fun value => last.scope.total.restrict value CubeSub.weaken)
      (last.parameter.natural point (forgetTime d))).symm.trans
      (last.scope.total.compose (last.parameter.apply point) (forgetTime d) CubeSub.weaken))

private abbrev sourceEdge (order : Bool) {d : Nat} (point : S.At d) :=
  f.value.value.apply (readLoop first.reader (first.checked order).output (first.parameter.apply point))

private abbrev targetEdge (order : Bool) {d : Nat} (point : S.At d) :=
  readLoop last.reader (last.checked order).output (last.parameter.apply point)

/-- Throughout comparison time the released square has the same
    two written J ends and the same original based sides. -/
def endpointAtTime {d : Nat} (order : Bool) (point : S.At d) :
    BasedSquare (data last.reader).over (last.scope.total.restrict (last.parameter.apply point) CubeSub.weaken)
      ((data last.reader).total.restrict ((data last.reader).point.apply (last.parameter.apply point)) CubeSub.weaken)
      ((data last.reader).total.restrict (sourceEdge f order point) CubeSub.weaken.lift)
      ((data last.reader).total.restrict (targetEdge (last := last) order point) CubeSub.weaken.lift) where
  value := (data last.reader).total.restrict (freeBridge f order point) (swapFresh (d+1))
  atBase := by
    let A := last.scope.total
    exact (((data last.reader).over.natural (freeBridge f order point) (swapFresh (d+1))).symm.trans
      (congrArg (fun cube => A.restrict cube (swapFresh (d+1))) (fixed_base f order point))).trans (by
        rw [A.compose, A.compose]
        exact congrArg (A.restrict (last.parameter.apply point)) (by funext axis; rfl))
  lower := by
    change (data last.reader).total.restrict ((data last.reader).total.restrict
      (freeBridge f order point) (swapFresh (d+1))) (CubeSub.close false) = _
    rw [(data last.reader).total.compose, swap_close]
    exact freeBridge_fixed_emitted f order false point
  upper := by
    change (data last.reader).total.restrict ((data last.reader).total.restrict
      (freeBridge f order point) (swapFresh (d+1))) (CubeSub.close true) = _
    rw [(data last.reader).total.compose, swap_close]
    exact freeBridge_fixed_emitted f order true point
  side sign := by
    change (data last.reader).total.restrict ((data last.reader).total.restrict
      (freeBridge f order point) (swapFresh (d+1))) (closeJ (d+1) sign) =
      (data last.reader).total.restrict ((data last.reader).total.restrict
        ((data last.reader).point.apply (last.parameter.apply point)) CubeSub.weaken) CubeSub.weaken
    rw [(data last.reader).total.compose, swap_close_lift]
    exact (fixed_point f order sign point).trans
      (((data last.reader).total.compose ((data last.reader).point.apply (last.parameter.apply point))
        CubeSub.weaken CubeSub.weaken.lift).symm.trans
          (restrict_weaken_lift (data last.reader).total ((data last.reader).point.apply (last.parameter.apply point))
            CubeSub.weaken))


private theorem weakenLift_closeLift {E : Context.{u}} {d : Nat} (value : E.At (d+1)) (side : Bool) :
    E.restrict (E.restrict value CubeSub.weaken.lift) (CubeSub.close side).lift = value := by
  rw [E.compose, CubeSub.lift_compose, weaken_close, cube_lift_identity, E.identity]

private theorem endpoint_end {d : Nat} (order side : Bool) (point : S.At d) :
    (data last.reader).total.restrict (endpointAtTime f order point).value (CubeSub.close side).lift.lift =
      if side then (data last.reader).total.restrict (upper last ((uniform f order).line point)) (swapFresh d)
      else (SignatureNativeTorusJTransport.compare first.reader last.reader first.parameter last.parameter
        f.value f.reads first.converts last.converts first.checked last.checked order point).value := by
  let E := (data last.reader).total
  change E.restrict (E.restrict (freeBridge f order point) (swapFresh (d+1))) (CubeSub.close side).lift.lift = _
  rw [E.compose, swap_lift_lift, ← E.compose]
  cases side
  · exact freeBridge_choice_original f order point
  · exact congrArg (fun cube => E.restrict cube (swapFresh d)) (freeBridge_choice_uniform f order point)

private theorem endpoint_natural {d e : Nat} (order : Bool) (point : S.At d) (sub : CubeSub d e) :
    (data last.reader).total.restrict (endpointAtTime f order point).value sub.lift.lift.lift =
      (endpointAtTime f order (S.restrict point sub)).value := by
  let E := (data last.reader).total
  change E.restrict (E.restrict (freeBridge f order point) (swapFresh (d+1))) sub.lift.lift.lift =
    E.restrict (freeBridge f order (S.restrict point sub)) (swapFresh (e+1))
  rw [E.compose, swap_lift_lift sub.lift, ← E.compose, freeBridge_natural]

private def uniformAt {d : Nat} (order : Bool) (point : S.At d) :
    BasedSquare (data last.reader).over (last.parameter.apply point) ((data last.reader).point.apply (last.parameter.apply point))
      (sourceEdge f order point) (targetEdge (last := last) order point) :=
  let cut := (endpointAtTime f order point).pull (CubeSub.close true)
  ⟨cut.value, cut.atBase.trans (congrArg (fun cube => last.scope.total.restrict cube (dropBoth d))
      (restrict_weaken_close last.scope.total (last.parameter.apply point) true)),
    cut.lower.trans (weakenLift_closeLift (sourceEdge f order point) true),
    cut.upper.trans (weakenLift_closeLift (targetEdge (last := last) order point) true),
    fun sign => (cut.side sign).trans (congrArg (fun cube => (data last.reader).total.restrict cube CubeSub.weaken)
      (restrict_weaken_close (data last.reader).total ((data last.reader).point.apply (last.parameter.apply point)) true))⟩

private theorem uniformAt_natural {d e : Nat} (order : Bool) (point : S.At d) (sub : CubeSub d e) :
    (data last.reader).total.restrict (uniformAt f order point).value sub.lift.lift =
      (uniformAt f order (S.restrict point sub)).value := by
  let E := (data last.reader).total
  change E.restrict (E.restrict (endpointAtTime f order point).value (CubeSub.close true).lift.lift) sub.lift.lift =
    E.restrict (endpointAtTime f order (S.restrict point sub)).value (CubeSub.close true).lift.lift
  calc
      _ = E.restrict (endpointAtTime f order point).value ((CubeSub.close true).lift.lift.thenDo sub.lift.lift) :=
        E.compose _ _ _
      _ = E.restrict (endpointAtTime f order point).value (sub.lift.lift.lift.thenDo (CubeSub.close true).lift.lift) := by
        apply congrArg
        exact (CubeSub.lift_compose _ _).trans
          ((congrArg CubeSub.lift ((CubeSub.lift_compose _ _).trans
            (congrArg CubeSub.lift (CubeSub.lift_close sub true).symm))).trans
              ((CubeSub.lift_compose _ _).trans (congrArg CubeSub.lift (CubeSub.lift_compose _ _))).symm)
      _ = _ := (E.compose _ _ _).symm.trans (congrArg (fun cube => E.restrict cube (CubeSub.close true).lift.lift)
        (endpoint_natural f order point sub))

section Pasting

variable {A E : Context.{u}} {over : Map E A} (choice : Kan Cofibrations.original over)
  {d : Nat} {parameter : A.At d} {point : E.At d} {sourceFirst sourceNext targetFirst targetNext : E.At (d+1)}

/-- Use the same ordered pasting as declared torus transport. -/
def paste (first : BasedSquare over parameter point sourceFirst targetFirst)
    (middle : BasedSquare over parameter point sourceFirst sourceNext)
    (last : BasedSquare over parameter point sourceNext targetNext) :
    BasedSquare over parameter point targetFirst targetNext :=
  BasedSquare.thenDo choice first.reverse (BasedSquare.thenDo choice middle last)

theorem paste_pull {e : Nat} (sub : CubeSub d e) {newBase : A.At e} {newPoint : E.At e}
    (atBase : A.restrict parameter sub = newBase) (atPoint : E.restrict point sub = newPoint)
    {sourceFirst' sourceNext' targetFirst' targetNext' : E.At (e+1)}
    (first : BasedSquare over parameter point sourceFirst targetFirst)
    (middle : BasedSquare over parameter point sourceFirst sourceNext)
    (last : BasedSquare over parameter point sourceNext targetNext)
    (first' : BasedSquare over newBase newPoint sourceFirst' targetFirst')
    (middle' : BasedSquare over newBase newPoint sourceFirst' sourceNext')
    (last' : BasedSquare over newBase newPoint sourceNext' targetNext')
    (keepFirst : E.restrict first.value sub.lift.lift = first'.value)
    (keepMiddle : E.restrict middle.value sub.lift.lift = middle'.value)
    (keepLast : E.restrict last.value sub.lift.lift = last'.value) :
    E.restrict (paste choice first middle last).value sub.lift.lift =
      (paste choice first' middle' last').value := by
  subst newBase
  subst newPoint
  exact BasedSquare.thenDo_pull choice sub first.reverse (BasedSquare.thenDo choice middle last)
    first'.reverse (BasedSquare.thenDo choice middle' last')
    ((restrict_reverseLine_lift E first.value sub.lift).trans
      (congrArg (fun item => E.restrict item (reverseLineSub (e+1))) keepFirst))
    (BasedSquare.thenDo_pull choice sub middle last middle' last' keepMiddle keepLast)

/-- Pasting depends on the three whole square values over the named
    base and point, with the original face equations determined by them. -/
theorem paste_same {newBase : A.At d} {newPoint : E.At d}
    (atBase : parameter = newBase) (atPoint : point = newPoint)
    {sourceFirst' sourceNext' targetFirst' targetNext' : E.At (d+1)}
    (first : BasedSquare over parameter point sourceFirst targetFirst)
    (middle : BasedSquare over parameter point sourceFirst sourceNext)
    (last : BasedSquare over parameter point sourceNext targetNext)
    (first' : BasedSquare over newBase newPoint sourceFirst' targetFirst')
    (middle' : BasedSquare over newBase newPoint sourceFirst' sourceNext')
    (last' : BasedSquare over newBase newPoint sourceNext' targetNext')
    (firstSame : first.value = first'.value) (middleSame : middle.value = middle'.value) (lastSame : last.value = last'.value) :
    (paste choice first middle last).value = (paste choice first' middle' last').value := by
  have seen := paste_pull choice (CubeSub.identity : CubeSub d d)
    ((A.identity parameter).trans atBase) ((E.identity point).trans atPoint) first middle last first' middle' last'
    (by rw [cube_lift_identity, cube_lift_identity, E.identity]; exact firstSame)
    (by rw [cube_lift_identity, cube_lift_identity, E.identity]; exact middleSame)
    (by rw [cube_lift_identity, cube_lift_identity, E.identity]; exact lastSame)
  rwa [cube_lift_identity, cube_lift_identity, E.identity] at seen

end Pasting

open SignatureSurface (MemberAt Term)
open SignatureNativeTorusSquareDecode (identity)
open SignatureNativeCheckedTorusProofNames (SquaresAt nameAt observe nameAt_whole)
open SignatureNativeTorusJTransport (sourceSquares imageRelation)

variable (certificate : MemberAt (identity first.reader (first.checked false).output (first.checked true).output).code)

private abbrev source := sourceSquares first.reader first.parameter first.converts first.checked certificate

private abbrev image {d : Nat} (point : S.At d) :=
  imageRelation first.reader last.reader first.parameter last.parameter f.value f.reads first.converts first.checked
    (source certificate) point

private theorem image_natural {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    (data last.reader).total.restrict (image f certificate point).value sub.lift.lift =
      (image f certificate (S.restrict point sub)).value :=
  (f.value.value.natural _ sub.lift.lift).trans (congrArg f.value.value.apply ((source certificate).natural point sub))

/-- The whole checked relation, using the uniform protected choices
    for its two endpoint comparisons. -/
def uniformSquares : SquaresAt last.reader (last.checked false).output (last.checked true).output last.parameter where
  square point := paste (ambient last.reader) (uniformAt f false point) (image f certificate point) (uniformAt f true point)
  natural point sub :=
    paste_pull (ambient last.reader) sub (last.parameter.natural point sub)
      (((data last.reader).point.natural (last.parameter.apply point) sub).trans
        (congrArg (data last.reader).point.apply (last.parameter.natural point sub))) _ _ _ _ _ _
      (uniformAt_natural f false point sub) (image_natural f certificate point sub) (uniformAt_natural f true point sub)

abbrev uniformProof :
    MemberAt (last.parameter.thenMap (identity last.reader (last.checked false).output (last.checked true).output).code) :=
  nameAt last.reader (last.checked false).output (last.checked true).output last.parameter (uniformSquares f certificate)

/-- Keep the actual source relation constant in comparison time and
    use the two protected higher endpoint comparisons on its sides. -/
def declaredCylinder {d : Nat} (point : S.At d) :
    BasedSquare (data last.reader).over (last.scope.total.restrict (last.parameter.apply point) CubeSub.weaken)
      ((data last.reader).total.restrict ((data last.reader).point.apply (last.parameter.apply point)) CubeSub.weaken)
      ((data last.reader).total.restrict (targetEdge (last := last) false point) CubeSub.weaken.lift)
      ((data last.reader).total.restrict (targetEdge (last := last) true point) CubeSub.weaken.lift) :=
  paste (ambient last.reader) (endpointAtTime f false point)
    ((image f certificate point).pull CubeSub.weaken) (endpointAtTime f true point)

theorem declaredCylinder_original {d : Nat} (point : S.At d) :
    (data last.reader).total.restrict (declaredCylinder f certificate point).value (CubeSub.close false).lift.lift =
      ((SignatureNativeTorusJTransport.transport first.reader last.reader first.parameter last.parameter
        f.value f.reads first.converts last.converts first.checked last.checked (source certificate)).square point).value := by
  exact paste_pull (ambient last.reader) (CubeSub.close false)
    (restrict_weaken_close last.scope.total (last.parameter.apply point) false)
    (restrict_weaken_close (data last.reader).total ((data last.reader).point.apply (last.parameter.apply point)) false)
    _ _ _ _ _ _
    (endpoint_end f false false point)
    (by
      change (data last.reader).total.restrict ((data last.reader).total.restrict (image f certificate point).value
        CubeSub.weaken.lift.lift) (CubeSub.close false).lift.lift = (image f certificate point).value
      rw [(data last.reader).total.compose, CubeSub.lift_compose, CubeSub.lift_compose,
        weaken_close, cube_lift_identity, cube_lift_identity, (data last.reader).total.identity])
    (endpoint_end f true false point)

theorem declaredCylinder_uniform {d : Nat} (point : S.At d) :
    (data last.reader).total.restrict (declaredCylinder f certificate point).value (CubeSub.close true).lift.lift =
      ((uniformSquares f certificate).square point).value := by
  exact paste_pull (ambient last.reader) (CubeSub.close true)
    (restrict_weaken_close last.scope.total (last.parameter.apply point) true)
    (restrict_weaken_close (data last.reader).total ((data last.reader).point.apply (last.parameter.apply point)) true)
    _ _ _ _ _ _ rfl
    (by
      change (data last.reader).total.restrict ((data last.reader).total.restrict (image f certificate point).value
        CubeSub.weaken.lift.lift) (CubeSub.close true).lift.lift = (image f certificate point).value
      rw [(data last.reader).total.compose, CubeSub.lift_compose, CubeSub.lift_compose,
        weaken_close, cube_lift_identity, cube_lift_identity, (data last.reader).total.identity])
    rfl


/-- The full declared relation cylinder is natural at the real
    exterior parameters, including substitutions mixing the axes. -/
theorem declaredCylinder_natural {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    (data last.reader).total.restrict (declaredCylinder f certificate point).value sub.lift.lift.lift =
      (declaredCylinder f certificate (S.restrict point sub)).value := by
  let E := (data last.reader).total
  let A := last.scope.total
  have base : A.restrict (A.restrict (last.parameter.apply point) CubeSub.weaken) sub.lift =
      A.restrict (last.parameter.apply (S.restrict point sub)) CubeSub.weaken :=
    (restrict_weaken_lift A (last.parameter.apply point) sub).trans
      (congrArg (fun cube => A.restrict cube CubeSub.weaken) (last.parameter.natural point sub))
  have named : E.restrict (E.restrict ((data last.reader).point.apply (last.parameter.apply point)) CubeSub.weaken) sub.lift =
      E.restrict ((data last.reader).point.apply (last.parameter.apply (S.restrict point sub))) CubeSub.weaken :=
    (restrict_weaken_lift E ((data last.reader).point.apply (last.parameter.apply point)) sub).trans
      (congrArg (fun cube => E.restrict cube CubeSub.weaken)
        (((data last.reader).point.natural (last.parameter.apply point) sub).trans
          (congrArg (data last.reader).point.apply (last.parameter.natural point sub))))
  have middle : E.restrict ((image f certificate point).pull CubeSub.weaken).value sub.lift.lift.lift =
      ((image f certificate (S.restrict point sub)).pull CubeSub.weaken).value := by
    change E.restrict (E.restrict (image f certificate point).value CubeSub.weaken.lift.lift) sub.lift.lift.lift =
      E.restrict (image f certificate (S.restrict point sub)).value CubeSub.weaken.lift.lift
    rw [E.compose, CubeSub.lift_compose, CubeSub.lift_compose, weaken_lift sub,
      ← CubeSub.lift_compose, ← CubeSub.lift_compose, ← E.compose, image_natural]
  exact paste_pull (ambient last.reader) sub.lift base named _ _ _ _ _ _
    (endpoint_natural f false point sub) middle (endpoint_natural f true point sub)

private abbrev actualCode := (identity last.reader (last.checked false).output (last.checked true).output).code

/-- Lower comparison time reads the exact member originally named by
    transportDeclared, with both of its original J endpoints. -/
theorem declaredCylinder_original_proof {d : Nat} (point : S.At d) :
    (data last.reader).total.restrict (declaredCylinder f certificate point).value (CubeSub.close false).lift.lift =
      observe last.reader (last.checked false).output (last.checked true).output
        ((SignatureLexical.decodedMap last.parameter (actualCode (last := last))).value.apply
          ((SignatureNativeTorusJTransport.transportDeclared first.reader last.reader first.parameter last.parameter
            f.value f.reads first.converts last.converts first.checked last.checked certificate).term.name.apply point)) :=
  (declaredCylinder_original f certificate point).trans
    (SignatureNativeTorusJTransport.targetProof_whole first.reader last.reader first.parameter last.parameter
      f.value f.reads first.converts last.converts first.checked last.checked (source certificate) point).symm

/-- Upper comparison time reads the native proof made with the
    uniform protected choices for both ends of the same relation. -/
theorem declaredCylinder_uniform_proof {d : Nat} (point : S.At d) :
    (data last.reader).total.restrict (declaredCylinder f certificate point).value (CubeSub.close true).lift.lift =
      observe last.reader (last.checked false).output (last.checked true).output
        ((SignatureLexical.decodedMap last.parameter (actualCode (last := last))).value.apply
          ((uniformProof f certificate).term.name.apply point)) :=
  (declaredCylinder_uniform f certificate point).trans
    (nameAt_whole last.reader (last.checked false).output (last.checked true).output last.parameter
      (uniformSquares f certificate) point).symm

end
end NatCubical.Glue.Sections.SignatureNativeTorusDeclaredRelationCoherence
