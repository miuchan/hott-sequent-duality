import CubicalSignatureNativeMarkedSpanSections

namespace NatCubical.Glue.Sections.SignatureNativeMarkedSpanCrossingDeformation

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (EndpointSpan)
open SignatureNativeMarkedSpanSections (chosen half half_lower half_upper section_leg crossing)
open RelativeMapHomotopy (CoherenceSquare)
open SquareAxes (closeJ dropBoth)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (S : EndpointSpan ends)

private abbrev X := S.apex.family.total
private abbrev p := S.apex.family.projection

def constant : RelativeMapHomotopy (p S) (p S) where
  line point := (X S).restrict point CubeSub.weaken
  lineAt point := ((p S).natural point CubeSub.weaken).symm
  natural point sub := restrict_weaken_lift (X S) point sub

private theorem join {d : Nat} (point : (X S).At d) :
    (X S).restrict ((half S false).line point) (CubeSub.close true) =
      (X S).restrict ((half S true).reverse.line point) (CubeSub.close false) :=
  (congrArg (fun map => map.value.apply point) (half_upper S false)).trans
    ((((half S true).reverse_end point false).trans (congrArg (fun map => map.value.apply point) (half_upper S true))).symm)

private def crossingBox {d : Nat} (point : (X S).At d) : TwoWallBox (p S) d :=
  Kan.concatenateBox ((p S).apply point) ((half S false).line point) ((half S true).reverse.line point)
    ((half S false).lineAt point) ((half S true).reverse.lineAt point) (join S point)

private theorem crossingBox_pull {d e : Nat} (point : (X S).At d) (sub : CubeSub d e) :
    (crossingBox S point).pull sub = crossingBox S ((X S).restrict point sub) := by
  apply TwoWallBox.eq_fields
  · exact (restrict_weaken_lift A ((p S).apply point) sub).trans
      (congrArg (A.restrict · CubeSub.weaken) ((p S).natural point sub))
  · exact (half S false).natural point sub
  · intro side
    cases side
    · change (X S).restrict ((X S).restrict ((X S).restrict ((half S false).line point) (CubeSub.close false)) CubeSub.weaken)
        sub.lift = (X S).restrict ((X S).restrict ((half S false).line ((X S).restrict point sub)) (CubeSub.close false))
          CubeSub.weaken
      rw [restrict_weaken_lift, Box.end_restrict, (half S false).natural]
    · exact (half S true).reverse.natural point sub

/-- The original chosen concatenation is the upper edge of its actual
    box filler, whose lower edge is the first fibre contraction. -/
def crossingSquare : CoherenceSquare (p S) (p S) where
  square point := (crossingBox S point).fill S.apex.kan
  over {d} point := ((crossingBox S point).fill_at S.apex.kan).trans
    ((A.compose ((p S).apply point) CubeSub.weaken CubeSub.weaken.lift).trans
      (congrArg (A.restrict ((p S).apply point)) (SquareAxes.dropBoth_other d)))
  natural point sub := ((crossingBox S point).fill_natural S.apex.kan sub).trans
    (congrArg (fun box => box.fill S.apex.kan) (crossingBox_pull S point sub))

private theorem square_end_eq {first next : RelativeMapHomotopy (p S) (p S)}
    (same : ∀ {d} (point : (X S).At d), first.line point = next.line point) : first = next := by
  obtain ⟨first, firstAt, firstNatural⟩ := first
  obtain ⟨next, nextAt, nextNatural⟩ := next
  have equal : @first = @next := funext fun _ => funext fun point => same point
  cases equal
  rfl

theorem crossingSquare_lower : (crossingSquare S).atEnd false = half S false :=
  square_end_eq S fun point => (crossingBox S point).fill_lower S.apex.kan

theorem crossingSquare_upper : (crossingSquare S).atEnd true = crossing S :=
  square_end_eq S fun point => S.apex.kan.cchmFilling.upper (crossingBox S point).box (crossingBox S point).allowed

theorem crossingSquare_signed (side : Bool) {d : Nat} (point : (X S).At d) :
    (S.leg side).value.apply ((X S).restrict ((crossingSquare S).square point) (closeJ d side)) =
      (ends side).family.total.restrict ((S.leg side).value.apply point) CubeSub.weaken := by
  refine (congrArg (S.leg side).value.apply ((crossingBox S point).fill_wall S.apex.kan side)).trans ?_
  cases side with
  | false =>
    let start := (X S).restrict ((half S false).line point) (CubeSub.close false)
    change (S.leg false).value.apply ((X S).restrict start CubeSub.weaken) = _
    have reads := congrArg (fun map => map.value.apply point) (half_lower S false)
    have split := congrArg (fun map => map.value.apply ((S.leg false).value.apply point)) (section_leg S false)
    exact ((S.leg false).value.natural start CubeSub.weaken).symm.trans
      (congrArg ((ends false).family.total.restrict · CubeSub.weaken)
        ((congrArg (S.leg false).value.apply reads).trans split))
  | true =>
    let start := (half S true).line point
    change (S.leg true).value.apply ((X S).restrict start (reverseLineSub d)) = _
    exact ((S.leg true).value.natural start (reverseLineSub d)).symm.trans
      ((congrArg ((ends true).family.total.restrict · (reverseLineSub d)) ((chosen S true).contractedFibres.overLine point)).trans
        (((ends true).family.total.compose _ _ _).trans
          (congrArg ((ends true).family.total.restrict ((S.leg true).value.apply point)) (reverseLine_weaken d))))

private def joinClock (d : Nat) : CubeSub (d+1) ((d+1)+1) :=
  Fin.cases (.join (.literal 0 true) (.literal 1 true)) (fun old => .literal old.succ.succ true)

private theorem joinClock_natural {d e : Nat} (sub : CubeSub d e) :
    (joinClock d).thenDo sub.lift.lift = sub.lift.thenDo (joinClock e) := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  change ((sub old).subst CubeSub.weaken).subst CubeSub.weaken = ((sub old).subst CubeSub.weaken).subst (joinClock e)
  have fixed : (CubeSub.weaken : CubeSub e (e+1)).thenDo (joinClock e) = CubeSub.weaken.thenDo CubeSub.weaken := rfl
  rw [Dimension.subst_compose, Dimension.subst_compose, fixed]

private theorem joinClock_outer_false (d : Nat) :
    CubeEquivalent ((joinClock d).thenDo (CubeSub.close false)) (CubeSub.identity : CubeSub (d+1) (d+1)) := by
  intro name valuation
  exact Fin.cases rfl (fun _ => rfl) name

private theorem joinClock_inner_false (d : Nat) :
    CubeEquivalent ((joinClock d).thenDo (closeJ d false)) (CubeSub.identity : CubeSub (d+1) (d+1)) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  exact Bool.or_false _

private theorem joinClock_outer_true (d : Nat) :
    CubeEquivalent ((joinClock d).thenDo (CubeSub.close true))
      ((CubeSub.close true : CubeSub (d+1) d).thenDo CubeSub.weaken) := by
  intro name valuation
  exact Fin.cases rfl (fun _ => rfl) name

private theorem joinClock_inner_true (d : Nat) :
    CubeEquivalent ((joinClock d).thenDo (closeJ d true))
      ((CubeSub.close true : CubeSub (d+1) d).thenDo CubeSub.weaken) := by
  intro name valuation
  refine Fin.cases ?_ (fun _ => rfl) name
  exact Bool.or_true _

/-- Move the lower end of the first fibre contraction forward to its
    upper end by the original cubical join connection. -/
def halfSquare : CoherenceSquare (p S) (p S) where
  square {d} point := (X S).restrict ((half S false).line point) (joinClock d)
  over point := by
    rw [← (p S).natural, (half S false).lineAt, A.compose]
    rfl
  natural point sub := by
    rw [(X S).compose, joinClock_natural, ← (X S).compose, (half S false).natural]

theorem halfSquare_lower : (halfSquare S).atEnd false = half S false :=
  square_end_eq S fun _point => ((X S).compose _ _ _).trans
    (((X S).congruent _ (joinClock_outer_false _)).trans ((X S).identity _))

private theorem halfSquare_top (cut : CubeSub ((d+1)+1) (d+1))
    (agrees : CubeEquivalent ((joinClock d).thenDo cut) ((CubeSub.close true : CubeSub (d+1) d).thenDo CubeSub.weaken))
    (point : (X S).At d) :
    (X S).restrict ((halfSquare S).square point) cut = (X S).restrict point CubeSub.weaken :=
  ((X S).compose _ _ _).trans (((X S).congruent _ agrees).trans (((X S).compose _ _ _).symm.trans
    (congrArg ((X S).restrict · CubeSub.weaken) (congrArg (fun map => map.value.apply point) (half_upper S false)))))

theorem halfSquare_upper : (halfSquare S).atEnd true = constant S :=
  square_end_eq S fun point => halfSquare_top S _ (joinClock_outer_true _) point

theorem halfSquare_signed (side : Bool) {d : Nat} (point : (X S).At d) :
    (S.leg side).value.apply ((X S).restrict ((halfSquare S).square point) (closeJ d side)) =
      (ends side).family.total.restrict ((S.leg side).value.apply point) CubeSub.weaken := by
  cases side with
  | false =>
    have reads : (X S).restrict ((halfSquare S).square point) (closeJ d false) = (half S false).line point :=
      ((X S).compose _ _ _).trans (((X S).congruent _ (joinClock_inner_false d)).trans ((X S).identity _))
    exact (congrArg (S.leg false).value.apply reads).trans ((chosen S false).contractedFibres.overLine point)
  | true =>
    exact (congrArg (S.leg true).value.apply (halfSquare_top S _ (joinClock_inner_true d) point)).trans
        ((S.leg true).value.natural point CubeSub.weaken).symm

end
end NatCubical.Glue.Sections.SignatureNativeMarkedSpanCrossingDeformation
