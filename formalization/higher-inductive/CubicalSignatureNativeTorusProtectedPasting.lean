import CubicalSignatureNativeTorusProtectedFreeFace
import CubicalSignatureNativeTorusSquarePostcomposition

namespace NatCubical.Glue.Sections.SignatureNativeTorusProtectedFreeFace

open BoundSides (CubeSub)
open SquareAxes (dropBoth closeJ swapFresh swap_lift_lift onK onJ onJ_close factorJ dropK dropJ)
open SignatureIdentityCompiler (Context)
open SignatureNativeTorusCells (BasedSquare)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusJComposition (Site Filled Request request read upper)
open SignatureNativeTorusExplicitFreeComparison (upperMap)
open SignatureNativeTorusDeclaredRelationCoherence (upper_base_of_request upper_side_of_request)
open SignatureNativeTorusProtectedFillers (hornUniform)

universe u

noncomputable section

variable {S : Context.{u}} (site : Site S) (order : Bool) (first next : Track site order)
  (joins : first.atEnd true = next.atEnd false)

private abbrev E := (data site.reader).total
private abbrev over := (data site.reader).over
private abbrev hornKan := (hornUniform (over site) (ambient site.reader)).kan

include joins in
private theorem junction {d : Nat} (point : S.At d) :
    (Filled site).restrict (first.line point) (CubeSub.close true) =
      (Filled site).restrict (next.line point) (CubeSub.close false) :=
  congrArg (fun map : FamilyMap (request site order) (read site) (Map.identityMap (Request site)) => map.value.apply point) joins

private abbrev hornBox {d : Nat} (point : S.At d) := Kan.concatenateBox ((request site order).apply point)
  (first.line point) (next.line point) (first.lineAt point) (next.lineAt point) (junction site order first next joins point)

private abbrev wholeHorn {d : Nat} (point : S.At d) := (hornBox site order first next joins point).fill (hornKan site)

/-- The last two directions of the protected concatenation are its
    common line and the chosen filling. Move the remaining intrinsic
    free-face direction behind both. -/
private abbrev rotate (d : Nat) : CubeSub (((d+1)+1)+1) (((d+1)+1)+1) :=
  (swapFresh (d+1)).thenDo (swapFresh d).lift

private theorem rotate_end (d : Nat) (side : Bool) :
    (rotate d).thenDo (CubeSub.close side) = (CubeSub.close side).lift.thenDo (swapFresh d) := by
  cases side <;> funext axis <;> exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) axis

private theorem rotate_k (d : Nat) (side : Bool) :
    (rotate d).thenDo (CubeSub.close side).lift = (CubeSub.close side).lift.lift.thenDo (swapFresh d) := by
  cases side <;> funext axis <;> exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) axis

private theorem rotate_j (d : Nat) (side : Bool) :
    (rotate d).thenDo (closeJ d side).lift = CubeSub.close side := by
  cases side <;> funext axis <;> exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) axis

private theorem rotate_lift {d e : Nat} (sub : CubeSub d e) :
    (rotate d).thenDo sub.lift.lift.lift = sub.lift.lift.lift.thenDo (rotate e) := by
  have inner : (swapFresh d).lift.thenDo sub.lift.lift.lift = sub.lift.lift.lift.thenDo (swapFresh e).lift :=
    (CubeSub.lift_compose (swapFresh d) sub.lift.lift).trans
      ((congrArg CubeSub.lift (swap_lift_lift sub)).trans (CubeSub.lift_compose sub.lift.lift (swapFresh e)).symm)
  exact (cube_compose _ _ _).trans ((congrArg (swapFresh (d+1)).thenDo inner).trans
    ((cube_compose _ _ _).symm.trans
      ((congrArg (fun maps => maps.thenDo (swapFresh e).lift) (swap_lift_lift sub.lift)).trans (cube_compose _ _ _))))

private theorem wholeHorn_held {d : Nat} (point : S.At d) :
    (read site).apply (wholeHorn site order first next joins point) =
      (request site order).apply (S.restrict point (dropBoth d)) :=
  ((hornBox site order first next joins point).fill_at (hornKan site)).trans
    (((Request site).compose ((request site order).apply point) CubeSub.weaken CubeSub.weaken.lift).trans
      ((request site order).natural point (dropBoth d)))

private abbrev parameter {d : Nat} (point : S.At d) := site.parameter.apply point
private abbrev basedPoint {d : Nat} (point : S.At d) := (data site.reader).point.apply (parameter site point)

private abbrev freeFill {d : Nat} (point : S.At d) : (E site).At (((d+1)+1)+1) :=
  (E site).restrict (upper site (wholeHorn site order first next joins point)) (rotate d)

include joins in
private def nextSquare {d : Nat} (point : S.At d) :
    BasedSquare (over site) (parameter site point) (basedPoint site point)
      (endEdge site order first true point) (endEdge site order next true point) where
  value := (square site order next point).value
  atBase := (square site order next point).atBase
  lower := (square site order next point).lower.trans (congrArg (upper site) (junction site order first next joins point)).symm
  upper := (square site order next point).upper
  side := (square site order next point).side

private abbrev targetBox {d : Nat} (point : S.At d) :=
  BasedSquare.pasteBox (square site order first point) (nextSquare site order first next joins point)

/-- Paste the two free-face squares in the ambient family, retaining
    the exact common edge of the protected lines. -/
abbrev pastedSquare {d : Nat} (point : S.At d) :=
  BasedSquare.thenDo (ambient site.reader) (square site order first point) (nextSquare site order first next joins point)

private theorem binding {d : Nat} (point : S.At d) :
    (over site).apply (freeFill site order first next joins point) = (targetBox site order first next joins point).box.parameter := by
  let A := site.scope.total
  have named := upper_base_of_request site order (S.restrict point (dropBoth d))
    (wholeHorn site order first next joins point) (wholeHorn_held site order first next joins point)
  change (over site).apply ((E site).restrict (upper site (wholeHorn site order first next joins point)) (rotate d)) =
    A.restrict (A.restrict (parameter site point) CubeSub.weaken) (dropBoth d).lift
  rw [← (over site).natural, named, ← site.parameter.natural, A.compose, A.compose, A.compose]
  rfl

private theorem face_value {d : Nat} (point : S.At d) (side : Bool) :
    (E site).restrict (freeFill site order first next joins point) (CubeSub.close side) =
      (E site).restrict (upper site ((Filled site).restrict (wholeHorn site order first next joins point) (CubeSub.close side)))
        (swapFresh d) := by
  change (E site).restrict ((E site).restrict (upper site (wholeHorn site order first next joins point)) (rotate d))
    (CubeSub.close side) = _
  rw [(E site).compose, rotate_end, ← (E site).compose]
  exact congrArg (fun cube => (E site).restrict cube (swapFresh d))
    ((upperMap site).natural (wholeHorn site order first next joins point) (CubeSub.close side))

private theorem lower {d : Nat} (point : S.At d) :
    (E site).restrict (freeFill site order first next joins point) (CubeSub.close false) =
      (targetBox site order first next joins point).cap :=
  (face_value site order first next joins point false).trans
    (congrArg (fun cube => (E site).restrict (upper site cube) (swapFresh d))
      ((hornBox site order first next joins point).fill_lower (hornKan site)))

private theorem wall_k {d : Nat} (point : S.At d) (side : Bool) :
    (E site).restrict (freeFill site order first next joins point) (CubeSub.close side).lift =
      (targetBox site order first next joins point).wallsK side := by
  change (E site).restrict ((E site).restrict (upper site (wholeHorn site order first next joins point)) (rotate d))
    (CubeSub.close side).lift = _
  rw [(E site).compose, rotate_k, ← (E site).compose]
  refine (congrArg (fun cube => (E site).restrict cube (swapFresh d))
    (((upperMap site).natural (wholeHorn site order first next joins point) (CubeSub.close side).lift).trans
      (congrArg (upperMap site).apply ((hornBox site order first next joins point).fill_wall (hornKan site) side)))).trans ?_
  cases side with
  | false =>
    let endpoint := (first.atEnd false).value.apply point
    have edge : (E site).restrict (square site order first point).value (CubeSub.close false) = upper site endpoint :=
      (square site order first point).lower
    change (E site).restrict (upper site ((Filled site).restrict endpoint CubeSub.weaken)) (swapFresh d) =
      (E site).restrict ((E site).restrict (square site order first point).value (CubeSub.close false)) CubeSub.weaken
    rw [edge]
    refine (congrArg (fun cube => (E site).restrict cube (swapFresh d)) ((upperMap site).natural endpoint CubeSub.weaken).symm).trans ?_
    change (E site).restrict ((E site).restrict (upper site endpoint) CubeSub.weaken.lift) (swapFresh d) = _
    rw [(E site).compose]
    exact congrArg ((E site).restrict (upper site endpoint)) (by
      funext axis
      exact Fin.cases rfl (fun _ => rfl) axis)
  | true => rfl

private theorem wall_j {d : Nat} (point : S.At d) (side : Bool) :
    (E site).restrict (freeFill site order first next joins point) (closeJ d side).lift =
      (targetBox site order first next joins point).wallsJ side := by
  change (E site).restrict ((E site).restrict (upper site (wholeHorn site order first next joins point)) (rotate d))
    (closeJ d side).lift = _
  rw [(E site).compose, rotate_j]
  refine (upper_side_of_request site order side (S.restrict point (dropBoth d))
    (wholeHorn site order first next joins point) (wholeHorn_held site order first next joins point)).trans ?_
  have edge : (E site).restrict (square site order first point).value (closeJ d side) =
      (E site).restrict (basedPoint site point) CubeSub.weaken := (square site order first point).side side
  change (data site.reader).point.apply (site.parameter.apply (S.restrict point (dropBoth d))) =
    (E site).restrict ((E site).restrict (square site order first point).value (closeJ d side)) CubeSub.weaken
  rw [edge, ← site.parameter.natural, ← (data site.reader).point.natural, (E site).compose]

/-- Taking the free face of the actual whole horn concatenation gives
    a supplied filler of precisely the based pasting box. -/
def freeFillImage {d : Nat} (point : S.At d) : FillingImage (targetBox site order first next joins point).box where
  value := freeFill site order first next joins point
  atParameter := binding site order first next joins point
  lower := lower site order first next joins point
  onSide sub visible := by
    let box := targetBox site order first next joins point
    let value := freeFill site order first next joins point
    have k (side : Bool) (active : (onK d side).holds sub) :
        (E site).restrict value sub.lift = box.side.value sub visible := by
      calc
        _ = (E site).restrict value ((CubeSub.close side).thenDo ((dropK d).thenDo sub)).lift :=
          (E site).congruent value (Extent.factor_newest side sub active).symm.lift
        _ = (E site).restrict ((E site).restrict value (CubeSub.close side).lift) ((dropK d).thenDo sub).lift := by
          rw [← CubeSub.lift_compose, ← (E site).compose]
        _ = _ := (congrArg (fun wall => (E site).restrict wall ((dropK d).thenDo sub).lift)
          (wall_k site order first next joins point side)).trans (box.side_k side sub active visible).symm
    have j (side : Bool) (active : (onJ d side).holds sub) :
        (E site).restrict value sub.lift = box.side.value sub visible := by
      calc
        _ = (E site).restrict value ((closeJ d side).thenDo ((dropJ d).thenDo sub)).lift :=
          (E site).congruent value (factorJ side sub active).symm.lift
        _ = (E site).restrict ((E site).restrict value (closeJ d side).lift) ((dropJ d).thenDo sub).lift := by
          rw [← CubeSub.lift_compose, ← (E site).compose]
        _ = _ := (congrArg (fun wall => (E site).restrict wall ((dropJ d).thenDo sub).lift)
          (wall_j site order first next joins point side)).trans (box.side_j side sub active visible).symm
    rcases visible with (kZero | kOne) | (jZero | jOne)
    · exact k false kZero
    · exact k true kOne
    · exact j false jZero
    · exact j true jOne

private theorem allowNewestTrue (degree : Nat) : Cofibrations.original.allows (Extent.newest degree true) :=
  Extent.newest_allowed degree true

/-- The top comparison preserves the common free endpoint edges of
    the protected concatenation and the chosen based pasting. -/
def pastingComparison {d : Nat} (point : S.At d) : (E site).At (((d+1)+1)+1) :=
  (freeFillImage site order first next joins point).preservation (ambient site.reader) allowNewestTrue
    (targetBox site order first next joins point).allowed

theorem pastingComparison_at {d : Nat} (point : S.At d) :
    (over site).apply (pastingComparison site order first next joins point) =
      site.scope.total.restrict (site.scope.total.restrict (parameter site point) (dropBoth d)) CubeSub.weaken := by
  let box := targetBox site order first next joins point
  refine ((freeFillImage site order first next joins point).preservation_at (ambient site.reader) allowNewestTrue box.allowed).trans ?_
  exact congrArg (fun base => site.scope.total.restrict base CubeSub.weaken)
    ((Box.end_restrict box.line (dropBoth d) true).symm.trans
      (congrArg (fun base => site.scope.total.restrict base (dropBoth d))
        (restrict_weaken_close site.scope.total (parameter site point) true)))

theorem pastingComparison_zero {d : Nat} (point : S.At d) :
    (E site).restrict (pastingComparison site order first next joins point) (CubeSub.close false) =
      (pastedSquare site order first next joins point).value :=
  (freeFillImage site order first next joins point).preservation_lower (ambient site.reader) allowNewestTrue
    (targetBox site order first next joins point).allowed

theorem pastingComparison_one {d : Nat} (point : S.At d) :
    (E site).restrict (pastingComparison site order first next joins point) (CubeSub.close true) =
      (square site order (RelativeMapHomotopy.concatenate (hornKan site) first next joins) point).value :=
  ((freeFillImage site order first next joins point).preservation_upper (ambient site.reader) allowNewestTrue
    (targetBox site order first next joins point).allowed).trans
    ((face_value site order first next joins point true).trans
      (congrArg (fun cube => (E site).restrict (upper site cube) (swapFresh d))
        ((hornKan site).cchmFilling.upper (hornBox site order first next joins point).box
          (hornBox site order first next joins point).allowed)))

theorem pastingComparison_fixed {d e : Nat} (point : S.At d) (sub : CubeSub ((d+1)+1) e)
    (active : (targetBox site order first next joins point).box.extent.holds sub) :
    (E site).restrict (pastingComparison site order first next joins point) sub.lift =
      (E site).restrict ((E site).restrict
        (BasedSquare.thenDo (ambient site.reader) (square site order first point)
          (nextSquare site order first next joins point)).value sub) CubeSub.weaken :=
  ((freeFillImage site order first next joins point).preservation_on_exterior (ambient site.reader) allowNewestTrue _ sub active).trans
    (congrArg (fun face => (E site).restrict face CubeSub.weaken)
      ((ambient site.reader).onSide (targetBox site order first next joins point).box _ sub active)).symm

theorem pastingComparison_k {d : Nat} (point : S.At d) (side : Bool) :
    (E site).restrict (pastingComparison site order first next joins point) (CubeSub.close side).lift =
      (E site).restrict ((if side then endEdge site order next true point else endEdge site order first false point)) CubeSub.weaken := by
  have active : (onK d side).holds (CubeSub.close side) := Extent.newest_close_active (d+1) side
  cases side
  · exact (pastingComparison_fixed site order first next joins point _ (.inl (.inl active))).trans
      (congrArg (fun edge => (E site).restrict edge CubeSub.weaken)
        ((BasedSquare.thenDo (ambient site.reader) (square site order first point) (nextSquare site order first next joins point)).lower))
  · exact (pastingComparison_fixed site order first next joins point _ (.inl (.inr active))).trans
      (congrArg (fun edge => (E site).restrict edge CubeSub.weaken)
        ((BasedSquare.thenDo (ambient site.reader) (square site order first point) (nextSquare site order first next joins point)).upper))

theorem pastingComparison_j {d : Nat} (point : S.At d) (side : Bool) :
    (E site).restrict (pastingComparison site order first next joins point) (closeJ d side).lift =
      (E site).restrict ((E site).restrict (basedPoint site point) CubeSub.weaken) CubeSub.weaken := by
  have active := onJ_close d side
  have wall : (targetBox site order first next joins point).box.extent.holds (closeJ d side) := by
    cases side
    · exact .inr (.inl active)
    · exact .inr (.inr active)
  exact (pastingComparison_fixed site order first next joins point _ wall).trans
    (congrArg (fun edge => (E site).restrict edge CubeSub.weaken)
      ((BasedSquare.thenDo (ambient site.reader) (square site order first point) (nextSquare site order first next joins point)).side side))

section Substitution

variable {d e : Nat} (point : S.At d) (sub : CubeSub d e)

private theorem hornBox_pull : (hornBox site order first next joins point).pull sub =
    hornBox site order first next joins (S.restrict point sub) := by
  apply TwoWallBox.eq_fields
  · exact (restrict_weaken_lift (Request site) ((request site order).apply point) sub).trans
      (congrArg (fun horn => (Request site).restrict horn CubeSub.weaken) ((request site order).natural point sub))
  · exact first.natural point sub
  · intro side
    cases side
    · let H := Filled site
      change H.restrict (H.restrict (H.restrict (first.line point) (CubeSub.close false)) CubeSub.weaken) sub.lift =
        H.restrict (H.restrict (first.line (S.restrict point sub)) (CubeSub.close false)) CubeSub.weaken
      exact (restrict_weaken_lift H (H.restrict (first.line point) (CubeSub.close false)) sub).trans
        (congrArg (fun endValue => H.restrict endValue CubeSub.weaken)
          ((Box.end_restrict (first.line point) sub false).trans
            (congrArg (fun path => H.restrict path (CubeSub.close false)) (first.natural point sub))))
    · exact next.natural point sub

private theorem wholeHorn_natural : (Filled site).restrict (wholeHorn site order first next joins point) sub.lift.lift =
    wholeHorn site order first next joins (S.restrict point sub) :=
  ((hornBox site order first next joins point).fill_natural (hornKan site) sub).trans
    (congrArg (fun box => box.fill (hornKan site)) (hornBox_pull site order first next joins point sub))

private theorem freeFill_natural : (E site).restrict (freeFill site order first next joins point) sub.lift.lift.lift =
    freeFill site order first next joins (S.restrict point sub) := by
  change (E site).restrict ((E site).restrict (upper site (wholeHorn site order first next joins point)) (rotate d))
    sub.lift.lift.lift = (E site).restrict (upper site (wholeHorn site order first next joins (S.restrict point sub))) (rotate e)
  rw [(E site).compose, rotate_lift, ← (E site).compose]
  exact congrArg (fun cube => (E site).restrict cube (rotate e))
    (((upperMap site).natural (wholeHorn site order first next joins point) sub.lift.lift).trans
      (congrArg (upperMap site).apply (wholeHorn_natural site order first next joins point sub)))

private theorem targetBox_pull : (targetBox site order first next joins point).box.pull sub.lift.lift =
    (targetBox site order first next joins (S.restrict point sub)).box :=
  ((targetBox site order first next joins point).box_pull sub).trans (congrArg FourWallBox.box
    (BasedSquare.pasteBox_pull (square site order first point) (nextSquare site order first next joins point) sub
      (site.parameter.natural point sub) (square site order first (S.restrict point sub))
      (nextSquare site order first next joins (S.restrict point sub))
      (square_natural site order first point sub) (square_natural site order next point sub)))

theorem pastingComparison_natural :
    (E site).restrict (pastingComparison site order first next joins point) sub.lift.lift.lift =
      pastingComparison site order first next joins (S.restrict point sub) :=
  ((freeFillImage site order first next joins point).preservation_pull (ambient site.reader) allowNewestTrue
    (targetBox site order first next joins point).allowed sub.lift.lift).trans
    (FillingImage.preservation_equal _ (ambient site.reader) allowNewestTrue _
      (targetBox_pull site order first next joins point sub) (freeFill_natural site order first next joins point sub)
      (targetBox site order first next joins (S.restrict point sub)).allowed)

end Substitution

end
end NatCubical.Glue.Sections.SignatureNativeTorusProtectedFreeFace
