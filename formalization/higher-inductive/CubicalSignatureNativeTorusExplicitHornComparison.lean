import CubicalSignatureNativeTorusJComposition

namespace NatCubical.Glue.Sections.SignatureNativeTorusExplicitHornComparison

open BoundSides (CubeSub)
open SquareAxes (dropBoth dropK dropJ dropJ_close closeJ onJ_close swapFresh swap_lift_lift
  restrict_weakenLift_liftLift)
open SignatureIdentityCompiler (Context)
open SignatureNativeTorusCells (Loops CompositeFiller BasedSquare)

universe u

noncomputable section

section Axes

private abbrev rotateTail (d : Nat) := (swapFresh d).thenDo (reverseLineSub d).lift

private abbrev rotate (d : Nat) := (rotateTail d).lift

private theorem rotate_end (d : Nat) (side : Bool) :
    (rotate d).thenDo (CubeSub.close side).lift.lift = (CubeSub.close (!side)).lift := by
  funext name
  cases side <;> exact Fin.cases rfl (fun first => Fin.cases rfl
    (fun second => Fin.cases rfl (fun _ => rfl) second) first) name

private theorem rotate_cap (d : Nat) (side : Bool) :
    (rotate d).thenDo (CubeSub.close side) = (CubeSub.close side).thenDo (rotateTail d) :=
  CubeSub.lift_close (rotateTail d) side

private theorem rotate_cap_old (d : Nat) :
    (CubeSub.weaken : CubeSub (d+1) ((d+1)+1)).thenDo (rotateTail d) = CubeSub.weaken.lift := by
  funext name
  exact Fin.cases rfl (fun _ => rfl) name

private theorem rotate_side (d : Nat) (side : Bool) :
    (rotate d).thenDo (closeJ (d+1) side) =
      (closeJ d side).lift.thenDo (reverseLineSub d).lift := by
  funext name
  cases side <;> exact Fin.cases rfl (fun first => Fin.cases rfl
    (fun second => Fin.cases rfl (fun _ => rfl) second) first) name

private theorem rotate_top (d : Nat) :
    (rotateTail d).thenDo (swapFresh d) = reverseLineSub (d+1) := by
  funext name
  exact Fin.cases rfl (fun first => Fin.cases rfl (fun _ => rfl) first) name

private theorem rotate_base (d : Nat) :
    ((CubeSub.weaken : CubeSub d (d+1)).thenDo (dropBoth d).lift).thenDo (rotate d) =
      (CubeSub.weaken : CubeSub d (d+1)).thenDo (dropBoth (d+1)) := by
  funext old
  rfl

private theorem rotate_restrict {d e : Nat} (sub : CubeSub d e) :
    (rotate d).thenDo sub.lift.lift.lift = sub.lift.lift.lift.thenDo (rotate e) := by
  have reversal : (reverseLineSub d).lift.thenDo sub.lift.lift =
      sub.lift.lift.thenDo (reverseLineSub e).lift := by
    rw [CubeSub.lift_compose, reverseLine_lift, ← CubeSub.lift_compose]
  have tail : (rotateTail d).thenDo sub.lift.lift = sub.lift.lift.thenDo (rotateTail e) := by
    unfold rotateTail
    rw [cube_compose, reversal, ← cube_compose, swap_lift_lift, cube_compose]
  exact ((CubeSub.lift_compose (rotateTail d) sub.lift.lift).trans
    ((congrArg CubeSub.lift tail).trans (CubeSub.lift_compose sub.lift.lift (rotateTail e)).symm))

end Axes

section Whole

variable {A E : Context.{u}} {over : Map E A} (kan : Kan Cofibrations.original over)
  {d : Nat} {parameter : A.At d} {loops : Loops over parameter} (selected : CompositeFiller loops)

private theorem namedAt : over.apply selected.value = A.restrict loops.box.line CubeSub.weaken.lift :=
  selected.atBase.trans (A.compose parameter CubeSub.weaken CubeSub.weaken.lift).symm

private theorem namedSide (side : Bool) :
    E.restrict selected.value (closeJ d side) = loops.box.walls side :=
  (selected.sides side).trans (loops.box_side side).symm

private abbrev comparisonBox :=
  loops.box.compareFillerBox kan selected.value (namedAt selected) selected.method (namedSide selected)

private theorem comparisonBox_pull {e : Nat} (sub : CubeSub d e) :
    (comparisonBox kan selected).pull sub = comparisonBox kan (selected.reindex sub) := by
  apply FourWallBox.eq_fields
  · exact restrict_weaken_lift A parameter sub
  · exact restrict_weaken_lift E loops.first sub.lift
  · intro side
    cases side
    · exact loops.fill_pull kan sub
    · rfl
  · intro side
    exact (restrict_weakenLift_liftLift E (loops.box.walls side) sub).trans
      (congrArg (fun cube => E.restrict cube CubeSub.weaken.lift)
        (congrArg (fun box : TwoWallBox over e => box.walls side) (loops.box_pull sub)))

private abbrev full := kan.cchmFilling.fill (comparisonBox kan selected).box (comparisonBox kan selected).allowed

private theorem full_end (side : Bool) :
    E.restrict (full kan selected) (CubeSub.close side).lift = (comparisonBox kan selected).wallsK side := by
  let box := comparisonBox kan selected
  let sub : CubeSub ((d+1)+1) (d+1) := CubeSub.close side
  have active : (SquareAxes.onK d side).holds sub := Extent.newest_close_active (d+1) side
  have present : box.box.extent.holds sub := by
    cases side
    · exact Or.inl (Or.inl active)
    · exact Or.inl (Or.inr active)
  exact (kan.cchmFilling.onSide box.box box.allowed sub present).trans
    ((box.side_k side sub active present).trans (by rw [dropK, weaken_close, cube_lift_identity, E.identity]))

private theorem full_wall (side : Bool) :
    E.restrict (full kan selected) (closeJ d side).lift = (comparisonBox kan selected).wallsJ side := by
  let box := comparisonBox kan selected
  let sub := closeJ d side
  have active : (SquareAxes.onJ d side).holds sub := onJ_close d side
  have present : box.box.extent.holds sub := by
    cases side
    · exact Or.inr (Or.inl active)
    · exact Or.inr (Or.inr active)
  exact (kan.cchmFilling.onSide box.box box.allowed sub present).trans
    ((box.side_j side sub active present).trans (by rw [dropJ_close, cube_lift_identity, E.identity]))

/-- The entire earlier explicit comparison filler, with the comparison
    coordinate made exterior and oriented from the transported filler
    to the target's selected filler. The original cap and walls remain. -/
def cylinder : CompositeFiller (loops.pull (CubeSub.weaken : CubeSub d (d+1))) where
  value := E.restrict (full kan selected) (rotate d)
  atBase := by
    refine ((over.natural (full kan selected) (rotate d)).symm.trans
      (congrArg (fun point => A.restrict point (rotate d)) (kan.cchmFilling.atParameter _ _))).trans ?_
    change A.restrict (A.restrict (A.restrict parameter CubeSub.weaken) (dropBoth d).lift) (rotate d) =
      A.restrict (A.restrict parameter CubeSub.weaken) (dropBoth (d+1))
    rw [A.compose, A.compose, ← cube_compose, rotate_base, ← A.compose]
  method := by
    rw [E.compose, rotate_cap, ← E.compose]
    refine (congrArg (fun item => E.restrict item (rotateTail d)) (kan.cchmFilling.lower _ _)).trans ?_
    change E.restrict (E.restrict loops.first CubeSub.weaken) (rotateTail d) =
      E.restrict loops.first CubeSub.weaken.lift
    rw [E.compose, rotate_cap_old]
  sides sign := by
    rw [E.compose, rotate_side, ← E.compose]
    refine (congrArg (fun item => E.restrict item (reverseLineSub d).lift) (full_wall kan selected sign)).trans ?_
    change E.restrict (E.restrict (loops.box.walls sign) CubeSub.weaken.lift) (reverseLineSub d).lift = _
    have unchanged : E.restrict (E.restrict (loops.box.walls sign) CubeSub.weaken.lift) (reverseLineSub d).lift =
        E.restrict (loops.box.walls sign) CubeSub.weaken.lift := by
      rw [E.compose, CubeSub.lift_compose, reverseLine_weaken]
    rw [unchanged, loops.box_side]
    cases sign
    · exact restrict_weaken_lift E loops.point CubeSub.weaken
    · rfl

theorem cylinder_end (side : Bool) :
    E.restrict (cylinder kan selected).value (CubeSub.close side).lift.lift =
      if side then loops.box.fill kan else selected.value := by
  change E.restrict (E.restrict (full kan selected) (rotate d)) (CubeSub.close side).lift.lift = _
  rw [E.compose, rotate_end]
  exact (full_end kan selected (!side)).trans (by cases side <;> rfl)

theorem cylinder_free :
    E.restrict (E.restrict (cylinder kan selected).value (CubeSub.close true)) (swapFresh d) =
      (selected.compareChosen kan).reverse.value := by
  have close : E.restrict (cylinder kan selected).value (CubeSub.close true) =
      E.restrict (E.restrict (full kan selected) (CubeSub.close true)) (rotateTail d) :=
    (E.compose (full kan selected) (rotate d) (CubeSub.close true)).trans
      ((congrArg (E.restrict (full kan selected)) (rotate_cap d true)).trans
        (E.compose (full kan selected) (CubeSub.close true) (rotateTail d)).symm)
  exact (congrArg (fun item => E.restrict item (swapFresh d)) close).trans
    ((E.compose (E.restrict (full kan selected) (CubeSub.close true)) (rotateTail d) (swapFresh d)).trans
      ((congrArg (E.restrict (E.restrict (full kan selected) (CubeSub.close true))) (rotate_top d)).trans
        (congrArg (fun item => E.restrict item (reverseLineSub (d+1)))
          (kan.cchmFilling.upper (comparisonBox kan selected).box (comparisonBox kan selected).allowed))))

theorem cylinder_natural {e : Nat} (sub : CubeSub d e) :
    E.restrict (cylinder kan selected).value sub.lift.lift.lift =
      (cylinder kan (selected.reindex sub)).value := by
  change E.restrict (E.restrict (full kan selected) (rotate d)) sub.lift.lift.lift =
    E.restrict (full kan (selected.reindex sub)) (rotate e)
  rw [E.compose, rotate_restrict, ← E.compose]
  let box := comparisonBox kan selected
  exact congrArg (fun item => E.restrict item (rotate e))
    ((kan.cchmFilling.natural box.box box.allowed sub.lift.lift).trans
      (kan.cchmFilling.fill_equal ((box.box_pull sub).trans
        (congrArg FourWallBox.box (comparisonBox_pull kan selected sub))) _ _))

end Whole


section Standard

variable {A E : Context.{u}} {over : Map E A} {d : Nat} {parameter : A.At d}
  (loops : Loops over parameter) (kan : Kan Cofibrations.original over)

/-- The selected ambient concatenation box fills the same whole horn
    as the written motive calculation. -/
def standardFiller : CompositeFiller loops where
  value := loops.box.fill kan
  atBase := (loops.box.fill_at kan).trans (A.compose parameter CubeSub.weaken CubeSub.weaken.lift)
  method := loops.box.fill_lower kan
  sides sign := (loops.box.fill_wall kan sign).trans (loops.box_side sign)

end Standard

section Sites

open SignatureNativeTorusCheckedFillers (data ambient loopsAt loop filler filler_result_concat)
open SignatureNativeTorusJTransport (transported transported_natural)
open SignatureNativeTorusJComposition (Site Filled Request Arrow selected request upper upper_named)
open SignatureNativeTorusProtectedFillers (nameFill nameFill_restrict same_horn hornUniform postFiller post_name)
open SignatureNativeRelativeSectionCubes (join join_end parallel parallel_end pathMap)

variable {S : Context.{u}} {first last : Site S} (f : Arrow first last)

private abbrev before (f : Arrow first last) (order : Bool) {d : Nat} (point : S.At d) :=
  transported first.reader last.reader first.parameter last.parameter f.value f.reads order point

private theorem loopAlignment (site : Site S) {d e : Nat} (order : Bool) (point : S.At d) (sub : CubeSub d e) :
    HEq ((loopsAt site.reader order (site.parameter.apply point)).pull sub)
      (loopsAt site.reader order (site.parameter.apply (S.restrict point sub))) := by
  have moved : (loopsAt site.reader order (site.parameter.apply point)).pull sub =
      loopsAt site.reader order (site.scope.total.restrict (site.parameter.apply point) sub) :=
    Loops.ext ((data site.reader).point.natural _ _) ((loop site.reader order).natural _ _)
      ((loop site.reader (!order)).natural _ _)
  exact (heq_of_eq moved).trans (by
    have names := site.parameter.natural point sub
    rw [names])

private theorem cylinderRetag {A E : Context.{u}} {over : Map E A} (kan : Kan Cofibrations.original over)
    {d : Nat} {left right : A.At d} (atBase : left = right)
    {before : Loops over left} {after : Loops over right} (aligned : HEq before after)
    (first : CompositeFiller before) (next : CompositeFiller after) (same : first.value = next.value) :
    (cylinder kan first).value = (cylinder kan next).value := by
  subst right
  cases eq_of_heq aligned
  exact congrArg (fun data => (cylinder kan data).value) (CompositeFiller.ext same)

private theorem standardRetag {A E : Context.{u}} {over : Map E A} (kan : Kan Cofibrations.original over)
    {d : Nat} {left right : A.At d} (atBase : left = right)
    {before : Loops over left} {after : Loops over right} (aligned : HEq before after) :
    (standardFiller before kan).value = (standardFiller after kan).value := by
  subst right
  cases eq_of_heq aligned
  rfl

def standard (site : Site S) (order : Bool) : Map S (Filled site) where
  apply point := nameFill (standardFiller (loopsAt site.reader order (site.parameter.apply point)) (ambient site.reader)).value
  natural point sub := (nameFill_restrict _ sub).trans
    (congrArg nameFill (((loopsAt site.reader order (site.parameter.apply point)).fill_pull (ambient site.reader) sub).trans
      (standardRetag (ambient site.reader) (site.parameter.natural point sub) (loopAlignment site order point sub))))

theorem standard_request (site : Site S) (order : Bool) :
    (standard site order).thenMap (SignatureNativeTorusJComposition.read site) = request site order :=
  Map.equal_of_apply_eq fun point => same_horn (data site.reader).over
    (standardFiller (loopsAt site.reader order (site.parameter.apply point)) (ambient site.reader))
    (filler site.reader order (site.parameter.apply point))

/-- The original explicit two-wall comparison is a protected line of
    full fillers, since its cap and both walls are constant in time. -/
def explicit (order : Bool) :
    RelativeMapHomotopy (request last order) (SignatureNativeTorusJComposition.read last) where
  line point := nameFill (cylinder (ambient last.reader) (before f order point)).value
  lineAt point := by
    let chosen := filler last.reader order (last.parameter.apply point)
    let recorded := SignatureNativeTorusJComposition.read last
    exact (same_horn (data last.reader).over (cylinder (ambient last.reader) (before f order point))
      (chosen.reindex CubeSub.weaken)).trans
        ((congrArg recorded.apply (nameFill_restrict chosen.value CubeSub.weaken).symm).trans
          (recorded.natural (nameFill chosen.value) CubeSub.weaken).symm)
  natural point sub := (nameFill_restrict _ sub.lift).trans
    (congrArg nameFill ((cylinder_natural (ambient last.reader) (before f order point) sub).trans
      (cylinderRetag (ambient last.reader) (last.parameter.natural point sub) (loopAlignment last order point sub)
        ((before f order point).reindex sub) (before f order (S.restrict point sub))
        (transported_natural first.reader last.reader first.parameter last.parameter f.value f.reads order point sub))))

private abbrev sourceChoice (order : Bool) := (selected first order).thenMap (postFiller (data first.reader).over f.value)

theorem explicit_end (order side : Bool) :
    ((explicit f order).atEnd side).value = if side then standard last order else sourceChoice f order := by
  apply Map.equal_of_apply_eq
  intro d point
  have comparison := (nameFill_restrict (cylinder (ambient last.reader) (before f order point)).value (CubeSub.close side)).trans
    (congrArg nameFill (cylinder_end (ambient last.reader) (before f order point) side))
  cases side
  · exact comparison.trans (post_name (data first.reader).over f.value _).symm
  · exact comparison

/-- The free face reads the exact earlier explicit comparator used in
    the transport of the written relation. -/
theorem explicit_free {d : Nat} (order : Bool) (point : S.At d) :
    (data last.reader).total.restrict (upper last ((explicit f order).line point)) (swapFresh d) =
      (SignatureNativeTorusJTransport.compare first.reader last.reader first.parameter last.parameter
        f.value f.reads first.converts last.converts first.checked last.checked order point).value :=
  (congrArg (fun item => (data last.reader).total.restrict item (swapFresh d))
    (upper_named last (cylinder (ambient last.reader) (before f order point)).value)).trans
      (cylinder_free (ambient last.reader) (before f order point))

/-- A uniform comparison to the very same complete ambient target
    filler as the explicit two-wall comparison. -/
def uniform (order : Bool) :
    RelativeMapHomotopy (request last order) (SignatureNativeTorusJComposition.read last) :=
  join (hornUniform (data last.reader).over (ambient last.reader)) (request last order)
    (sourceChoice f order) (standard last order) (SignatureNativeTorusJComposition.sameRequest f order)
    (standard_request last order)

theorem uniform_end (order side : Bool) :
    ((uniform f order).atEnd side).value = if side then standard last order else sourceChoice f order :=
  join_end (hornUniform (data last.reader).over (ambient last.reader)) (request last order)
    (sourceChoice f order) (standard last order) (SignatureNativeTorusJComposition.sameRequest f order)
    (standard_request last order) side

private theorem same_ends (order side : Bool) :
    ((explicit f order).atEnd side).value = ((uniform f order).atEnd side).value :=
  (explicit_end f order side).trans (uniform_end f order side).symm

/-- Join the explicit and uniform protected choices by one higher
    relative homotopy fixing both complete endpoint fillers and the
    prescribed original horn. -/
def bridge (order : Bool) :=
  parallel (hornUniform (data last.reader).over (ambient last.reader)) (request last order)
    (explicit f order) (uniform f order) (same_ends f order)

theorem bridge_end (order side : Bool) :
    ((bridge f order).atEnd side).value =
      if side then pathMap (request last order) (uniform f order) else pathMap (request last order) (explicit f order) :=
  parallel_end (hornUniform (data last.reader).over (ambient last.reader)) (request last order)
    (explicit f order) (uniform f order) (same_ends f order) side

theorem standard_checked {d : Nat} (site : Site S) (order : Bool) (point : S.At d) :
    upper site ((standard site order).apply point) =
      SignatureNativeTorusSquareDecode.readLoop site.reader (site.checked order).output (site.parameter.apply point) := by
  let loops := loopsAt site.reader order (site.parameter.apply point)
  let choice := ambient site.reader
  exact (upper_named site (standardFiller loops choice).value).trans
    ((choice.cchmFilling.upper loops.box.box loops.box.allowed).trans
      ((filler_result_concat site.reader order (site.parameter.apply point)).symm.trans
        (SignatureNativeTorusActualMotive.emitted_value site.reader order site.converts (site.checked order).call
          (site.checked order).output (site.checked order).returned (site.parameter.apply point)).symm))

end Sites

end
end NatCubical.Glue.Sections.SignatureNativeTorusExplicitHornComparison
