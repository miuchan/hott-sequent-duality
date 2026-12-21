import CubicalSignatureAlgebraMapPathComposition
import CubicalPresheafPathBaseChangeCoherence

namespace NatCubical.Glue.Sections.Kan

open BoundSides (CubeSub)

universe u v w x

variable {inside : Presheaf.{u}} {outside : Presheaf.{v}} {firstBase : Presheaf.{w}} {nextBase : Presheaf.{x}}
  {firstOver : Map inside firstBase} {nextOver : Map outside nextBase} {base : Map firstBase nextBase}

private theorem twoWall_mapBox (map : FamilyMap firstOver nextOver base) {d : Nat}
    (before : TwoWallBox firstOver d) (after : TwoWallBox nextOver d)
    (line : base.apply before.line = after.line) (cap : map.value.apply before.cap = after.cap)
    (walls : ∀ side, map.value.apply (before.walls side) = after.walls side) : map.mapBox before.box = after.box := by
  apply Box.ext_components
  · exact (base.natural before.line CubeSub.weaken.lift).symm.trans
      (congrArg (fun point => nextBase.restrict point CubeSub.weaken.lift) line)
  · rfl
  · exact cap
  · intro e sub initial final
    rcases initial with lower | upper
    · change map.value.apply (before.side.value sub (.inl lower)) = after.side.value sub (.inl lower)
      rw [before.side_zero sub lower, after.side_zero sub lower]
      exact (map.value.natural (before.walls false) (exteriorMap sub).lift).symm.trans
        (congrArg (fun wall => outside.restrict wall (exteriorMap sub).lift) (walls false))
    · change map.value.apply (before.side.value sub (.inr upper)) = after.side.value sub (.inr upper)
      rw [before.side_one sub upper, after.side_one sub upper]
      exact (map.value.natural (before.walls true) (exteriorMap sub).lift).symm.trans
        (congrArg (fun wall => outside.restrict wall (exteriorMap sub).lift) (walls true))

private theorem concatenateBox_mapped (map : FamilyMap firstOver nextOver base) {d : Nat}
    {parameter : firstBase.At d} {mapped : nextBase.At d} {p q : inside.At (d+1)} {p' q' : outside.At (d+1)}
    (atP : firstOver.apply p = firstBase.restrict parameter CubeSub.weaken)
    (atQ : firstOver.apply q = firstBase.restrict parameter CubeSub.weaken)
    (joins : inside.restrict p (CubeSub.close true) = inside.restrict q (CubeSub.close false))
    (atP' : nextOver.apply p' = nextBase.restrict mapped CubeSub.weaken)
    (atQ' : nextOver.apply q' = nextBase.restrict mapped CubeSub.weaken)
    (joins' : outside.restrict p' (CubeSub.close true) = outside.restrict q' (CubeSub.close false))
    (parameters : base.apply parameter = mapped) (first : map.value.apply p = p') (next : map.value.apply q = q') :
    map.mapBox (concatenateBox parameter p q atP atQ joins).box = (concatenateBox mapped p' q' atP' atQ' joins').box := by
  let original := concatenateBox parameter p q atP atQ joins
  let moved := concatenateBox mapped p' q' atP' atQ' joins'
  refine twoWall_mapBox map original moved ?_ first ?_
  · exact (base.natural parameter CubeSub.weaken).symm.trans
      (congrArg (fun point => nextBase.restrict point CubeSub.weaken) parameters)
  · intro side
    cases side
    · exact (map.value.natural (inside.restrict p (CubeSub.close false)) CubeSub.weaken).symm.trans
        (congrArg (fun point => outside.restrict point CubeSub.weaken)
          ((map.value.natural p (CubeSub.close false)).symm.trans
            (congrArg (fun line => outside.restrict line (CubeSub.close false)) first)))
    · exact next

section ChosenConcatenation

variable (map : FamilyMap firstOver nextOver base)
  (before : Kan Cofibrations.original firstOver) (after : Kan Cofibrations.original nextOver)
  (preserves : map.Preserves before after) {d : Nat}
  {parameter : firstBase.At d} {mapped : nextBase.At d} {p q : inside.At (d+1)} {p' q' : outside.At (d+1)}
  (atP : firstOver.apply p = firstBase.restrict parameter CubeSub.weaken)
  (atQ : firstOver.apply q = firstBase.restrict parameter CubeSub.weaken)
  (joins : inside.restrict p (CubeSub.close true) = inside.restrict q (CubeSub.close false))
  (atP' : nextOver.apply p' = nextBase.restrict mapped CubeSub.weaken)
  (atQ' : nextOver.apply q' = nextBase.restrict mapped CubeSub.weaken)
  (joins' : outside.restrict p' (CubeSub.close true) = outside.restrict q' (CubeSub.close false))
  (parameters : base.apply parameter = mapped) (first : map.value.apply p = p') (next : map.value.apply q = q')

include preserves parameters first next

/-- A map preserving the chosen Kan operations also preserves actual
    two-wall concatenation, with the transported parameter and inputs. -/
theorem concatenate_preserved :
    map.value.apply (before.concatenate parameter p q atP atQ joins) = after.concatenate mapped p' q' atP' atQ' joins' :=
  (preserves _ _).trans (after.compose_equal (concatenateBox_mapped map atP atQ joins atP' atQ' joins' parameters first next) _ _)

/-- A map preserving the chosen Kan operations transports the whole
    selected concatenation filler with its retained filling direction. -/
theorem concatenate_fill_preserved :
    map.value.apply ((concatenateBox parameter p q atP atQ joins).fill before) =
      (concatenateBox mapped p' q' atP' atQ' joins').fill after :=
  (FamilyMap.Preserves.filling map preserves (fun degree => Extent.newest_allowed degree false) _ _).trans
    (after.cchmFilling.fill_equal (concatenateBox_mapped map atP atQ joins atP' atQ' joins' parameters first next) _ _)

end ChosenConcatenation

end NatCubical.Glue.Sections.Kan

namespace NatCubical.Glue.Sections.RelativeMapHomotopy

open BoundSides (CubeSub)
open SquareAxes (closeJ dropBoth swapFresh swap_close swap_close_lift swap_lift_lift dropBoth_swap)

universe u v

variable {source target : Presheaf.{u}} {context : Presheaf.{v}}
  {overSource : Map source context} {overTarget : Map target context}

set_option hygiene false in
local notation "Endpoint" => FamilyMap overSource overTarget (Map.identityMap context)

/-- A whole relative square whose two path-endpoint sides are
    literally the stationary lines of the prescribed family maps. -/
structure FixedSquare (lower upper : Endpoint) where
  coherence : CoherenceSquare overSource overTarget
  fixed : ∀ {d} (point : source.At d) (side : Bool),
    target.restrict (coherence.square point) (closeJ d side) =
      target.restrict ((if side then upper else lower).value.apply point) CubeSub.weaken

namespace FixedSquare

variable {lower upper : Endpoint}

abbrev atEnd (square : FixedSquare lower upper) (side : Bool) : RelativeMapHomotopy overSource overTarget :=
  CoherenceSquare.atEnd square.coherence side

/-- The relative paths with these exact endpoint sections form a
    displayed type over the whole original source presheaf. -/
def pathFamily (lower upper : Endpoint) : PathLine source overTarget where
  line point := context.restrict (overSource.apply point) CubeSub.weaken
  natural point sub := (restrict_weaken_lift context (overSource.apply point) sub).trans
    (congrArg (fun base => context.restrict base CubeSub.weaken) (overSource.natural point sub))
  endpoint side := (if side then upper else lower).value
  endpoint_at side point := ((if side then upper else lower).over point).trans
    (restrict_weaken_close context (overSource.apply point) side).symm

private theorem double_base {d : Nat} (point : source.At d) :
    context.restrict (overSource.apply (source.restrict point CubeSub.weaken)) CubeSub.weaken =
      context.restrict (overSource.apply point) (dropBoth d) :=
  (congrArg (fun parameter => context.restrict parameter CubeSub.weaken)
    (overSource.natural point CubeSub.weaken).symm).trans (context.compose _ _ _)

private theorem swap_restrict {d e : Nat} (cube : target.At ((d + 1) + 1)) (sub : CubeSub d e) :
    target.restrict (target.restrict cube (swapFresh d)) sub.lift.lift =
      target.restrict (target.restrict cube sub.lift.lift) (swapFresh e) := by
  rw [target.compose, target.compose, swap_lift_lift]

private theorem swap_twice (d : Nat) : (swapFresh d).thenDo (swapFresh d) = CubeSub.identity := by
  funext coordinate
  refine Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) coordinate

private theorem reswap {d : Nat} (cube : target.At ((d + 1) + 1)) :
    target.restrict (target.restrict cube (swapFresh d)) (swapFresh d) = cube := by
  rw [target.compose, swap_twice, target.identity]

set_option hygiene false in
local notation "Paths" => (pathFamily lower upper).displayed
set_option hygiene false in
local notation "RelPaths" => RelativeMapHomotopy (Map.identityMap source) (Paths).projection
set_option hygiene false in
local notation "PathSection" => FamilyMap (Map.identityMap source) (Paths).projection (Map.identityMap source)

/-- Exchange the two fresh axes. The old coherence coordinate then
    varies between sections of the fixed-endpoint path family. -/
def encode (square : FixedSquare lower upper) : RelPaths where
  line {d} point :=
    ⟨source.restrict point CubeSub.weaken, {
      value := target.restrict (square.coherence.square point) (swapFresh d)
      atLine := (overTarget.natural (square.coherence.square point) (swapFresh d)).symm.trans
        ((congrArg (fun base => context.restrict base (swapFresh d)) (square.coherence.over point)).trans
          ((context.compose (overSource.apply point) (dropBoth d) (swapFresh d)).trans
            ((congrArg (context.restrict (overSource.apply point)) (dropBoth_swap d)).trans (double_base point).symm)))
      endpoint side := by
        rw [target.compose, swap_close]
        exact (square.fixed point side).trans ((if side then upper else lower).value.natural point CubeSub.weaken) }⟩
  lineAt _ := rfl
  natural point sub := by
    let named := restrict_weaken_lift source point sub
    refine Sigma.ext named (PathLine.Member.heq_value named ?_)
    exact (swap_restrict (square.coherence.square point) sub).trans
      (congrArg (fun cube => target.restrict cube (swapFresh _)) (square.coherence.natural point sub))

/-- Turn a line of sections of the fixed path family back into a
    relative square. Membership forces both fixed sides of the square. -/
def decode (motion : RelPaths) : FixedSquare lower upper where
  coherence := {
    square := fun {d} point => target.restrict (motion.line point).2.value (swapFresh d)
    over := fun {d} point => by
      let selected := motion.line point
      have atSource : selected.1 = source.restrict point CubeSub.weaken := motion.lineAt point
      have original : overTarget.apply selected.2.value = context.restrict (overSource.apply point) (dropBoth d) :=
        selected.2.atLine.trans ((congrArg (fun parameter => context.restrict (overSource.apply parameter) CubeSub.weaken) atSource).trans
          (double_base point))
      exact (overTarget.natural selected.2.value (swapFresh d)).symm.trans
        ((congrArg (fun base => context.restrict base (swapFresh d)) original).trans
          ((context.compose _ _ _).trans (congrArg (context.restrict (overSource.apply point)) (dropBoth_swap d))))
    natural := fun {_ e} point sub =>
      (swap_restrict (motion.line point).2.value sub).trans
        (congrArg (fun (value : (Paths).total.At (e + 1)) => target.restrict value.2.value (swapFresh e))
          (motion.natural point sub)) }
  fixed point side := by
    change target.restrict (target.restrict (motion.line point).2.value (swapFresh _)) (closeJ _ side) = _
    rw [target.compose, swap_close_lift]
    exact ((motion.line point).2.endpoint side).trans
      ((congrArg (fun base => (if side then upper else lower).value.apply base) (motion.lineAt point)).trans
        ((if side then upper else lower).value.natural point CubeSub.weaken).symm)

private theorem hom_ext {S T : Presheaf.{u}} {C : Presheaf.{v}} {a : Map S C} {b : Map T C}
    {first next : RelativeMapHomotopy a b} (whole : @first.line = @next.line) : first = next := by
  cases first
  cases next
  cases whole
  rfl

private theorem square_ext {first next : FixedSquare lower upper}
    (whole : @first.coherence.square = @next.coherence.square) : first = next := by
  cases first with
  | mk first hf =>
    cases next with
    | mk next hg =>
      have coherence : first = next := by
        cases first
        cases next
        cases whole
        rfl
      cases coherence
      rfl

theorem decode_encode (square : FixedSquare lower upper) : decode square.encode = square := by
  apply square_ext
  funext degree point
  exact reswap (square.coherence.square point)

theorem encode_decode (motion : RelPaths) : (decode motion).encode = motion := by
  apply hom_ext
  funext degree point
  exact Sigma.ext (motion.lineAt point).symm (PathLine.Member.heq_value (motion.lineAt point).symm (reswap (motion.line point).2.value))

/-- A section of the fixed path type gives the actual whole relative
    path between its named endpoint maps. -/
def readSection (sectionValue : PathSection) : RelativeMapHomotopy overSource overTarget where
  line point := (sectionValue.value.apply point).2.value
  lineAt point := (sectionValue.value.apply point).2.atLine.trans
    (congrArg (fun base => context.restrict (overSource.apply base) CubeSub.weaken) (sectionValue.over point))
  natural point sub := congrArg (fun member => member.2.value) (sectionValue.value.natural point sub)

theorem readSection_injective : Function.Injective (readSection (lower := lower) (upper := upper)) := by
  intro before after same
  apply FamilyMap.equal_of_value_eq
  intro degree point
  let named := (before.over point).trans (after.over point).symm
  exact Sigma.ext named (PathLine.Member.heq_value named
    (congrArg (fun read : RelativeMapHomotopy overSource overTarget => read.line point) same))

theorem decode_end (motion : RelPaths) (side : Bool) : (decode motion).atEnd side = readSection (motion.atEnd side) := by
  apply hom_ext
  funext degree point
  change target.restrict (target.restrict (motion.line point).2.value (swapFresh degree)) (CubeSub.close side) =
    target.restrict (motion.line point).2.value (closeJ degree side)
  rw [target.compose, swap_close]

theorem encode_end (square : FixedSquare lower upper) (side : Bool) :
    readSection (square.encode.atEnd side) = square.atEnd side :=
  (decode_end square.encode side).symm.trans (congrArg (fun actual => atEnd actual side) (decode_encode square))

private theorem encoded_join (first next : FixedSquare lower upper) (joins : first.atEnd true = next.atEnd false) :
    first.encode.atEnd true = next.encode.atEnd false :=
  readSection_injective (((encode_end first true).trans joins).trans (encode_end next false).symm)

section Composition

variable (ambient : Kan Cofibrations.original overTarget) (first next : FixedSquare lower upper)
  (joins : first.atEnd true = next.atEnd false)

private abbrev pathKan := (pathFamily lower upper).kan ambient

/-- Compose in the actual fibrant path family. Its membership
    equations enforce the named stationary sides after decoding. -/
def concatenate : FixedSquare lower upper :=
  decode (RelativeMapHomotopy.concatenate (pathKan ambient) first.encode next.encode (encoded_join first next joins))

theorem concatenate_left : (concatenate ambient first next joins).atEnd false = first.atEnd false := by
  let motion := RelativeMapHomotopy.concatenate (pathKan ambient) first.encode next.encode (encoded_join first next joins)
  exact (decode_end motion false).trans
    ((congrArg readSection (RelativeMapHomotopy.concatenate_left (pathKan ambient) first.encode next.encode _)).trans
      (encode_end first false))

theorem concatenate_right : (concatenate ambient first next joins).atEnd true = next.atEnd true := by
  let motion := RelativeMapHomotopy.concatenate (pathKan ambient) first.encode next.encode (encoded_join first next joins)
  exact (decode_end motion true).trans
    ((congrArg readSection (RelativeMapHomotopy.concatenate_right (pathKan ambient) first.encode next.encode _)).trans
      (encode_end next true))

end Composition

section Reverse

private def flip {S T : Presheaf.{u}} {C : Presheaf.{v}} {a : Map S C} {b : Map T C}
    (motion : RelativeMapHomotopy a b) : RelativeMapHomotopy a b where
  line {d} point := T.restrict (motion.line point) (reverseLineSub d)
  lineAt point := by rw [← b.natural, motion.lineAt, C.compose, reverseLine_weaken]
  natural point sub := (restrict_reverseLine_lift T (motion.line point) sub).trans
    (congrArg (fun line => T.restrict line (reverseLineSub _)) (motion.natural point sub))

private theorem flip_end {S T : Presheaf.{u}} {C : Presheaf.{v}} {a : Map S C} {b : Map T C}
    (motion : RelativeMapHomotopy a b) (side : Bool) : (flip motion).atEnd side = motion.atEnd (!side) :=
  FamilyMap.equal_of_value_eq fun point => restrict_reverseLine_close T (motion.line point) side

private theorem flip_twice {S T : Presheaf.{u}} {C : Presheaf.{v}} {a : Map S C} {b : Map T C}
    (motion : RelativeMapHomotopy a b) : flip (flip motion) = motion := by
  apply hom_ext
  funext degree point
  exact restrict_reverseLine_twice T (motion.line point)

/-- Reverse only the coherence coordinate; the two path endpoint
    maps stay fixed. -/
def reverse (square : FixedSquare lower upper) : FixedSquare lower upper :=
  decode (flip square.encode)

theorem reverse_end (square : FixedSquare lower upper) (side : Bool) : square.reverse.atEnd side = square.atEnd (!side) :=
  (decode_end (flip square.encode) side).trans
    ((congrArg readSection (flip_end square.encode side)).trans (encode_end square (!side)))

theorem reverse_reverse (square : FixedSquare lower upper) : square.reverse.reverse = square := by
  unfold reverse
  rw [encode_decode, flip_twice, decode_encode]

end Reverse

section SourceChange

variable {earlier : Presheaf.{u}} (change : Map earlier source)

/-- Substitute the source parameter in the whole square and the two named endpoints. -/
def precompose (square : FixedSquare lower upper) :
    FixedSquare (precomposeEnd change lower) (precomposeEnd change upper) where
  coherence := square.coherence.precompose change
  fixed point side := by
    cases side
    · exact square.fixed (change.apply point) false
    · exact square.fixed (change.apply point) true

theorem precompose_atEnd (square : FixedSquare lower upper) (side : Bool) :
    (square.precompose change).atEnd side = RelativeMapHomotopy.precompose change (square.atEnd side) :=
  rfl

private theorem pathLine_ext {base : Presheaf.{u}} {first next : PathLine base overTarget}
    (line : @first.line = @next.line) (endpoint : first.endpoint = next.endpoint) : first = next := by
  cases first
  cases next
  cases line
  cases endpoint
  rfl

theorem pathFamily_precompose :
    pathFamily (precomposeEnd change lower) (precomposeEnd change upper) =
      (pathFamily lower upper).precompose change := by
  apply pathLine_ext
  · rfl
  · funext side
    cases side <;> rfl

private def along {data : PathLine earlier overTarget}
    (same : data = (pathFamily lower upper).precompose change) :
    FamilyMap data.displayed.projection (pathFamily lower upper).displayed.projection change :=
  same ▸ (pathFamily lower upper).precomposeMap change

private theorem along_member {data : PathLine earlier overTarget}
    (same : data = (pathFamily lower upper).precompose change) {d : Nat} (value : data.displayed.total.At d) :
    ((along change same).value.apply value).2.value = value.2.value := by
  subst data
  rfl

private theorem along_preserves {data : PathLine earlier overTarget}
    (same : data = (pathFamily lower upper).precompose change) (ambient : Kan Cofibrations.original overTarget) :
    (along change same).Preserves (data.kan ambient) ((pathFamily lower upper).kan ambient) := by
  subst data
  exact (pathFamily lower upper).precomposeMap_preserves change ambient

private abbrev sourceMap := along change (pathFamily_precompose (lower := lower) (upper := upper) change)

private theorem sourceMap_encode (square : FixedSquare lower upper) {d : Nat} (point : earlier.At d) :
    (sourceMap (lower := lower) (upper := upper) change).value.apply ((square.precompose change).encode.line point) =
      square.encode.line (change.apply point) := by
  let moved := (square.precompose change).encode.line point
  have base := ((sourceMap (lower := lower) (upper := upper) change).over moved).trans
    (change.natural point CubeSub.weaken).symm
  exact Sigma.ext base (PathLine.Member.heq_value base (along_member change _ moved))

/-- Precomposing the source commutes strictly with the chosen fixed-square composition. -/
theorem concatenate_precompose (ambient : Kan Cofibrations.original overTarget) (first next : FixedSquare lower upper)
    (joins : first.atEnd true = next.atEnd false) :
    (concatenate ambient first next joins).precompose change =
      concatenate ambient (first.precompose change) (next.precompose change)
        (congrArg (RelativeMapHomotopy.precompose change) joins) := by
  let movedFirst := first.precompose change
  let movedNext := next.precompose change
  let movedJoin : movedFirst.atEnd true = movedNext.atEnd false := congrArg (RelativeMapHomotopy.precompose change) joins
  let comparison := sourceMap (lower := lower) (upper := upper) change
  let motion := RelativeMapHomotopy.concatenate (pathFamily lower upper |>.kan ambient)
    first.encode next.encode (encoded_join first next joins)
  let moved := RelativeMapHomotopy.concatenate
    (pathFamily (precomposeEnd change lower) (precomposeEnd change upper) |>.kan ambient)
    movedFirst.encode movedNext.encode (encoded_join movedFirst movedNext movedJoin)
  apply square_ext
  funext d point
  have chosen : comparison.value.apply (moved.line point) = motion.line (change.apply point) :=
    Kan.concatenate_preserved comparison _ _ (along_preserves change _ ambient)
      (movedFirst.encode.lineAt point) (movedNext.encode.lineAt point)
      (congrArg (fun line : FamilyMap (Map.identityMap earlier) _ (Map.identityMap earlier) => line.value.apply point)
        (encoded_join movedFirst movedNext movedJoin))
      (first.encode.lineAt (change.apply point)) (next.encode.lineAt (change.apply point))
      (congrArg (fun line : PathSection => line.value.apply (change.apply point)) (encoded_join first next joins))
      rfl (sourceMap_encode change first point) (sourceMap_encode change next point)
  exact congrArg (fun value => target.restrict value (swapFresh d))
    ((congrArg (fun cube : (Paths).total.At (d + 1) => cube.2.value) chosen).symm.trans
      (along_member change _ (moved.line point)))

end SourceChange

end FixedSquare

end NatCubical.Glue.Sections.RelativeMapHomotopy
