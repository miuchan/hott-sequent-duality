import CubicalOpenSystemMixedSubstitution
import CubicalRussellCompositionIso

namespace NatCubical.Glue.Sections.ComposedKanInference.NativePresentation

open BoundSides (CubeSub Dimension)
open AnnotatedJudgementCheck (RawBox Row)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledRussellProducts (Small)

/-- Another checked display of a native type over the same coded base.
The code witnesses realize an actual composition-preserving
isomorphism of the displayed presheaves. -/
structure Change (source : Family) where
  type : Small source.context.family
  formation : FormationCompiler.Derivation source.context.family type
  codes : Codes source.context type
  kernel : Kernel codes
  iso : FibrantIso source.type type
  forward : {d : Nat} → source.Code d → codes.Code d
  backward : {d : Nat} → codes.Code d → source.Code d
  forward_exact : ∀ {d} (written : source.Code d),
    codes.denote (forward written) = iso.forward.value.apply (source.codes.denote written)
  backward_exact : ∀ {d} (written : codes.Code d),
    source.codes.denote (backward written) = iso.backward.value.apply (codes.denote written)

abbrev Change.family {source : Family} (change : Change source) : Family :=
  ⟨source.context, change.type, change.formation, change.codes, change.kernel⟩

variable {source : Family}

def Change.forwardRule (change : Change source) : Unary source change.family :=
  ⟨change.iso.forward.value, change.forward, change.forward_exact⟩

def Change.backwardRule (change : Change source) : Unary change.family source :=
  ⟨change.iso.backward.value, change.backward, change.backward_exact⟩

theorem Change.forward_injective (change : Change source) {d : Nat} {a b : source.At d}
    (equal : change.iso.forward.value.apply a = change.iso.forward.value.apply b) : a = b :=
  (change.iso.backward_forward a).symm.trans
    ((congrArg change.iso.backward.value.apply equal).trans (change.iso.backward_forward b))

theorem Change.backward_forward_code (change : Change source) (code : source.Code d) :
    source.codes.denote (change.backward (change.forward code)) = source.codes.denote code := by
  rw [change.backward_exact, change.forward_exact, change.iso.backward_forward]

theorem Change.forward_backward_code (change : Change source) (code : change.family.Code d) :
    change.codes.denote (change.forward (change.backward code)) = change.codes.denote code := by
  rw [change.forward_exact, change.backward_exact, change.iso.forward_backward]

theorem Change.forward_equal (change : Change source) (left right : source.Code d) :
    change.codes.equal (change.forward left) (change.forward right) = source.codes.equal left right := by
  apply Bool.eq_iff_iff.mpr
  rw [change.codes.equal_iff, source.codes.equal_iff, change.forward_exact, change.forward_exact]
  exact ⟨change.forward_injective, congrArg change.iso.forward.value.apply⟩

theorem Change.forward_restrict (change : Change source) (written : source.Code d) (sub : CubeSub d e) :
    change.codes.denote (change.forward (source.codes.rename written sub)) =
      change.codes.denote (change.codes.rename (change.forward written) sub) := by
  rw [change.forward_exact, source.codes.rename_denote, change.codes.rename_denote, change.forward_exact]
  exact (change.iso.forward.value.natural _ sub).symm

def Change.row (change : Change source) (row : Row source.codes.language d) :
    Row change.codes.language d :=
  ⟨row.guard, change.forward row.line⟩

def Change.rawBox (change : Change source) (raw : RawBox source.codes.language source.context d) :
    RawBox change.codes.language source.context d :=
  ⟨raw.parameter, change.forward raw.cap, raw.rows.map change.row⟩

private theorem Change.line_on (change : Change source) (written : source.Code (d+1)) (sub : CubeSub d e) :
    change.family.restrict (change.codes.denote (change.forward written)) sub.lift =
      change.iso.forward.value.apply (source.restrict (source.codes.denote written) sub.lift) := by
  rw [change.forward_exact]
  exact change.iso.forward.value.natural _ _

private theorem Change.lower_on (change : Change source) (written : source.Code (d+1)) (sub : CubeSub d e) :
    change.family.restrict (change.family.restrict (change.codes.denote (change.forward written)) sub.lift)
      (CubeSub.close false) = change.iso.forward.value.apply
        (source.restrict (source.restrict (source.codes.denote written) sub.lift) (CubeSub.close false)) := by
  rw [change.line_on]
  exact change.iso.forward.value.natural _ _

private theorem Change.cap_on (change : Change source) (written : source.Code d) (sub : CubeSub d e) :
    change.family.restrict (change.codes.denote (change.forward written)) sub =
      change.iso.forward.value.apply (source.restrict (source.codes.denote written) sub) := by
  rw [change.forward_exact]
  exact change.iso.forward.value.natural _ _

/-- All boundary obligations are preserved and reflected by changing
native display. Pairwise intersections use whole open lines. -/
theorem Change.valid_iff (change : Change source) (raw : RawBox source.codes.language source.context d) :
    RawBox.Valid change.codes.projection (change.rawBox raw) ↔ RawBox.Valid source.codes.projection raw := by
  have cap : change.type.family.projection.apply (change.codes.denote (change.forward raw.cap)) =
      source.type.family.projection.apply (source.codes.denote raw.cap) :=
    (congrArg change.type.family.projection.apply (change.forward_exact raw.cap)).trans (change.iso.forward.over _)
  constructor
  · intro valid
    constructor
    · exact cap.symm.trans valid.capAt
    · intro row listed e sub active
      have same := valid.lower (change.row row) (List.mem_map_of_mem listed) sub active
      change change.family.restrict (change.family.restrict (change.codes.denote (change.forward row.line)) sub.lift)
        (CubeSub.close false) = change.family.restrict (change.codes.denote (change.forward raw.cap)) sub at same
      rw [change.lower_on, change.cap_on] at same
      exact change.forward_injective same
    · intro row listed e sub active
      have same := valid.overLine (change.row row) (List.mem_map_of_mem listed) sub active
      change change.type.family.projection.apply
        (change.family.restrict (change.codes.denote (change.forward row.line)) sub.lift) = _ at same
      rw [change.line_on, change.iso.forward.over] at same
      exact same
    · have pairs := List.pairwise_map.mp valid.agrees
      apply pairs.imp
      intro left right agree e sub before after
      have same := agree sub before after
      change change.family.restrict (change.codes.denote (change.forward left.line)) sub.lift =
        change.family.restrict (change.codes.denote (change.forward right.line)) sub.lift at same
      rw [change.line_on, change.line_on] at same
      exact change.forward_injective same
  · intro valid
    constructor
    · exact cap.trans valid.capAt
    · intro row listed e sub active
      obtain ⟨origin, member, rfl⟩ := List.mem_map.mp listed
      change change.family.restrict (change.family.restrict (change.codes.denote (change.forward origin.line)) sub.lift)
        (CubeSub.close false) = change.family.restrict (change.codes.denote (change.forward raw.cap)) sub
      rw [change.lower_on, change.cap_on]
      exact congrArg change.iso.forward.value.apply (valid.lower origin member sub active)
    · intro row listed e sub active
      obtain ⟨origin, member, rfl⟩ := List.mem_map.mp listed
      change change.type.family.projection.apply
        (change.family.restrict (change.codes.denote (change.forward origin.line)) sub.lift) = _
      rw [change.line_on, change.iso.forward.over]
      exact valid.overLine origin member sub active
    · apply List.pairwise_map.mpr
      apply valid.agrees.imp
      intro left right agree e sub before after
      change change.family.restrict (change.codes.denote (change.forward left.line)) sub.lift =
        change.family.restrict (change.codes.denote (change.forward right.line)) sub.lift
      rw [change.line_on, change.line_on]
      exact congrArg change.iso.forward.value.apply (agree sub before after)

theorem Change.check_box (change : Change source) (raw : RawBox source.codes.language source.context d) :
    (change.rawBox raw).check change.codes.projection = raw.check source.codes.projection := by
  apply Bool.eq_iff_iff.mpr
  rw [RawBox.check_iff, RawBox.check_iff, change.valid_iff]

/-- Certified semantic boxes agree strictly after transport of every
actual input value. -/
theorem Change.box_exact (change : Change source) {raw : RawBox source.codes.language source.context d}
    (old : RawBox.Checked source.codes.projection raw)
    (new : RawBox.Checked change.codes.projection (change.rawBox raw)) :
    change.iso.forward.mapBox old.box = new.box := by
  apply Box.ext_components
  · exact old.parameter_exact.trans new.parameter_exact.symm
  · apply Extent.ext_holds
    intro e sub
    change old.box.extent.holds sub ↔ new.box.extent.holds sub
    rw [old.extent_exact, new.extent_exact]
    constructor
    · rintro ⟨row, listed, active⟩
      exact ⟨change.row row, List.mem_map_of_mem listed, active⟩
    · rintro ⟨row, listed, active⟩
      obtain ⟨origin, member, rfl⟩ := List.mem_map.mp listed
      exact ⟨origin, member, active⟩
  · change change.iso.forward.value.apply old.box.cap = new.box.cap
    rw [old.cap_exact, new.cap_exact]
    exact (change.forward_exact raw.cap).symm
  · intro e sub oldActive newActive
    obtain ⟨row, listed, active⟩ := (old.extent_exact sub).mp oldActive
    have origin := old.row_exact sub oldActive row listed active
    have dest := new.row_exact sub newActive (change.row row) (List.mem_map_of_mem listed) active
    change change.iso.forward.value.apply (old.box.side.value sub oldActive) = new.box.side.value sub newActive
    rw [origin, dest]
    exact (change.line_on row.line sub).symm

/-- A heterogeneous family conversion commutes with actual selected
composition, including when the two kernels produce different codes. -/
theorem Change.compose_exact (change : Change source) (raw : RawBox source.codes.language source.context d)
    (before : RawBox.Valid source.codes.projection raw) :
    change.codes.denote (change.kernel.result (change.rawBox raw) ((change.valid_iff raw).mpr before)) =
      change.iso.forward.value.apply (source.codes.denote (source.kernel.result raw before)) := by
  rw [change.kernel.result_exact, source.kernel.result_exact]
  let old := raw.certify source.codes.projection ((raw.check_iff _).mpr before)
  let new := (change.rawBox raw).certify change.codes.projection
    (((change.rawBox raw).check_iff _).mpr ((change.valid_iff raw).mpr before))
  exact ((change.iso.forward_preserves old.box old.allowed).trans
    (change.type.kan.compose_equal (change.box_exact old new) _ _)).symm

/-- A change of presentation for every family appearing in a derivation.
Each registered local rule is transported along its input and output isomorphisms. -/
abbrev Catalogue := ∀ (original : Family), Change original

variable (catalogue : Catalogue)

def Catalogue.unary {original target : Family} (rule : Unary original target) :
    Unary (catalogue original).family (catalogue target).family where
  value := (catalogue original).iso.backward.value.thenMap
    (rule.value.thenMap (catalogue target).iso.forward.value)
  code input := (catalogue target).forward (rule.code ((catalogue original).backward input))
  sound input := by
    change (catalogue target).codes.denote ((catalogue target).forward
      (rule.code ((catalogue original).backward input))) = _
    rw [Change.forward_exact, rule.sound, Change.backward_exact]
    rfl

private theorem evaluate_congr {left right target : Family} (rule : Binary left right target)
    {d : Nat} {l₁ l₂ : left.At d} {r₁ r₂ : right.At d} (sameLeft : l₁ = l₂) (sameRight : r₁ = r₂)
    (firstProof : rule.valid l₁ r₁) (nextProof : rule.valid l₂ r₂) :
    rule.evaluate l₁ r₁ firstProof = rule.evaluate l₂ r₂ nextProof := by
  subst l₂
  subst r₂
  rfl

def Catalogue.binary {left right target : Family} (rule : Binary left right target) :
    Binary (catalogue left).family (catalogue right).family (catalogue target).family where
  valid first next := rule.valid ((catalogue left).iso.backward.value.apply first)
    ((catalogue right).iso.backward.value.apply next)
  check first next := rule.check ((catalogue left).backward first) ((catalogue right).backward next)
  check_iff first next := by
    rw [rule.check_iff, Change.backward_exact, Change.backward_exact]
  evaluate first next passed := (catalogue target).iso.forward.value.apply
    (rule.evaluate ((catalogue left).iso.backward.value.apply first)
      ((catalogue right).iso.backward.value.apply next) passed)
  code first next passed := (catalogue target).forward (rule.code
    ((catalogue left).backward first) ((catalogue right).backward next)
    (by erw [Change.backward_exact, Change.backward_exact]; exact passed))
  sound first next passed := by
    erw [Change.forward_exact, rule.sound]
    have firstEq := (catalogue left).backward_exact first
    have nextEq := (catalogue right).backward_exact next
    exact congrArg (catalogue target).iso.forward.value.apply (evaluate_congr rule firstEq nextEq _ _)
  valid_restrict proof sub := by
    change rule.valid ((catalogue left).iso.backward.value.apply _) ((catalogue right).iso.backward.value.apply _)
    erw [← (catalogue left).iso.backward.value.natural, ← (catalogue right).iso.backward.value.natural]
    exact rule.valid_restrict proof sub
  natural {_ _ first second} passed sub := by
    refine ((catalogue target).iso.forward.value.natural _ sub).trans ?_
    refine (congrArg (catalogue target).iso.forward.value.apply (rule.natural passed sub)).trans ?_
    have sameLeft := (catalogue left).iso.backward.value.natural first sub
    have sameRight := (catalogue right).iso.backward.value.natural second sub
    exact congrArg (catalogue target).iso.forward.value.apply (evaluate_congr rule sameLeft sameRight _ _)

mutual

/-- Replay a heterogeneous core derivation in new native presentations.
Variables instantiated in an ordinary context are the same
already checked input expressions, transported with the rest of the tree. -/
def Catalogue.term (catalogue : Catalogue) {original : Family} : Term original d → Term (catalogue original).family d
  | .known field => .known ((catalogue original).forwardRule.finish field)
  | .given code => .given ((catalogue original).forward code)
  | .unary rule child => .unary (catalogue.unary rule) (catalogue.term child)
  | .binary rule first next => .binary (catalogue.binary rule) (catalogue.term first) (catalogue.term next)
  | .compose parameter cap sides => .compose parameter (catalogue.term cap) (catalogue.rows sides)

def Catalogue.rows (catalogue : Catalogue) {original : Family} : Rows original d → Rows (catalogue original).family d
  | .nil => .nil
  | .cons guard line rest => .cons guard (catalogue.term line) (catalogue.rows rest)

end


private def stored (original : Family) (written : original.Code d) : original.Field d :=
  ⟨written, .given (original.codes.denote written)⟩

private def storedRows (original : Family) (rows : List (Row original.codes.language d)) :
    original.codes.RowFields d :=
  ⟨rows, fun index => .given (original.codes.denote (rows.get index).line)⟩

private def rawResult (original : Family) (raw : RawBox original.codes.language original.context d) :
    Option (original.Code d) :=
  if accepted : raw.check original.codes.projection = true then
    some (original.kernel.result raw ((raw.check_iff original.codes.projection).mp accepted))
  else none

private theorem raw_congr_one (original : Family) {before after : RawBox original.codes.language original.context d}
    (parameter : original.context.denote after.parameter = original.context.denote before.parameter)
    (cap : original.codes.denote after.cap = original.codes.denote before.cap)
    (rows : RecursiveKanJudgements.rowObservations original.codes after.rows =
      RecursiveKanJudgements.rowObservations original.codes before.rows)
    (valid : RawBox.Valid original.codes.projection before) :
    ∃ transported : RawBox.Valid original.codes.projection after,
      original.codes.denote (original.kernel.result after transported) =
        original.codes.denote (original.kernel.result before valid) := by
  obtain ⟨witness, equal⟩ := original.kernel.finish_congr
    (base := before.parameter) (newBase := after.parameter)
    (cap := stored original before.cap) (newCap := stored original after.cap)
    (rows := storedRows original before.rows) (newRows := storedRows original after.rows)
    valid parameter cap rows
  exact ⟨witness, equal⟩

private theorem rawResult_congr (original : Family) {before after : RawBox original.codes.language original.context d}
    (parameter : original.context.denote after.parameter = original.context.denote before.parameter)
    (cap : original.codes.denote after.cap = original.codes.denote before.cap)
    (rows : RecursiveKanJudgements.rowObservations original.codes after.rows =
      RecursiveKanJudgements.rowObservations original.codes before.rows) :
    (rawResult original before).map original.codes.denote = (rawResult original after).map original.codes.denote := by
  by_cases yes : before.check original.codes.projection = true
  · have first := (before.check_iff original.codes.projection).mp yes
    obtain ⟨next, exact⟩ := raw_congr_one original parameter cap rows first
    have accepted := (after.check_iff original.codes.projection).mpr next
    rw [rawResult, rawResult, dite_eq_left yes, dite_eq_left accepted]
    exact congrArg some exact.symm
  · have off : after.check original.codes.projection ≠ true := by
      intro accepted
      obtain ⟨originally, _⟩ := raw_congr_one original parameter.symm cap.symm rows.symm
        ((after.check_iff original.codes.projection).mp accepted)
      exact yes ((before.check_iff original.codes.projection).mpr originally)
    rw [rawResult, rawResult, dite_eq_right yes, dite_eq_right off]

private theorem option_read {a : Option α} {b : Option β} (readA : α → γ) (readB : β → γ) :
    Option.Rel (fun x y => readA x = readB y) a b ↔ a.map readA = b.map readB := by
  cases a <;> cases b <;> simp

private theorem bind_related {first : Option α} {next : Option β} {R : α → β → Prop}
    {S : γ → δ → Prop} {checkFirst : α → Option γ} {checkNext : β → Option δ}
    (matched : Option.Rel R first next)
    (step : ∀ a b, R a b → Option.Rel S (checkFirst a) (checkNext b)) :
    Option.Rel S (first.bind checkFirst) (next.bind checkNext) := by
  cases matched with
  | none => exact .none
  | some related => exact step _ _ related

private theorem map_related {first : Option α} {next : Option β} {R : α → β → Prop}
    {S : γ → δ → Prop} {mapFirst : α → γ} {mapNext : β → δ}
    (matched : Option.Rel R first next)
    (step : ∀ a b, R a b → S (mapFirst a) (mapNext b)) :
    Option.Rel S (first.map mapFirst) (next.map mapNext) := by
  cases matched with
  | none => exact .none
  | some related => exact .some (step _ _ related)

/-- Correspondence for code representations is expressed on actual
members of the current displayed fibre. -/
def Change.Matches (change : Change source) (first : source.Code d) (next : change.family.Code d) : Prop :=
  change.iso.forward.value.apply (source.codes.denote first) = change.codes.denote next

def Change.RowsMatch (change : Change source) (first : List (Row source.codes.language d))
    (next : List (Row change.codes.language d)) : Prop :=
  RecursiveKanJudgements.rowObservations change.codes (first.map change.row) =
    RecursiveKanJudgements.rowObservations change.codes next

private theorem matched_reverse (change : Change source) {first : source.Code d} {next : change.family.Code d}
    (matchCodes : change.Matches first next) :
    source.codes.denote (change.backward next) = source.codes.denote first := by
  rw [change.backward_exact, ← matchCodes, change.iso.backward_forward]

private theorem unary_matched {original target : Family} (rule : Unary original target)
    {first : original.Code d} {next : (catalogue original).family.Code d}
    (matchesInput : (catalogue original).Matches first next) :
    (catalogue target).Matches (rule.code first) ((catalogue.unary rule).code next) := by
  unfold Change.Matches
  change _ = (catalogue target).codes.denote ((catalogue target).forward
    (rule.code ((catalogue original).backward next)))
  rw [Change.forward_exact, rule.sound, rule.sound, matched_reverse _ matchesInput]

private def binaryCode {left right target : Family} (rule : Binary left right target)
    (first : left.Code d) (second : right.Code d) : Option (target.Code d) :=
  if ready : rule.check first second = true then some (rule.code first second ((rule.check_iff first second).mp ready))
  else none

private theorem binary_matched {left right target : Family} (rule : Binary left right target)
    {left1 : left.Code d} {left2 : (catalogue left).family.Code d}
    {right1 : right.Code d} {right2 : (catalogue right).family.Code d}
    (leftMatch : (catalogue left).Matches left1 left2)
    (rightMatch : (catalogue right).Matches right1 right2) :
    Option.Rel (catalogue target).Matches (binaryCode rule left1 right1)
      (binaryCode (catalogue.binary rule) left2 right2) := by
  have l := matched_reverse _ leftMatch
  have r := matched_reverse _ rightMatch
  have guard : (catalogue.binary rule).check left2 right2 = rule.check left1 right1 := by
    apply Bool.eq_iff_iff.mpr
    change rule.check ((catalogue left).backward left2) ((catalogue right).backward right2) = true ↔ _
    rw [rule.check_iff, rule.check_iff, l, r]
  by_cases ready : rule.check left1 right1 = true
  · have targetReady := guard.trans ready
    rw [binaryCode, binaryCode, dite_eq_left ready, dite_eq_left targetReady]
    apply Option.Rel.some
    unfold Change.Matches
    erw [Change.forward_exact, rule.sound, rule.sound]
    exact congrArg (catalogue target).iso.forward.value.apply (evaluate_congr rule l.symm r.symm _ _)
  · have targetOff := fun yes => ready (guard.symm.trans yes)
    rw [binaryCode, binaryCode, dite_eq_right ready, dite_eq_right targetOff]
    exact .none

private theorem compose_matched (change : Change source) (parameter : source.context.Code (d+1))
    {oldCap : source.Code d} {newCap : change.family.Code d}
    {oldRows : List (Row source.codes.language d)} {newRows : List (Row change.codes.language d)}
    (cap : change.Matches oldCap newCap) (rows : change.RowsMatch oldRows newRows) :
    Option.Rel change.Matches
      (rawResult source ⟨parameter, oldCap, oldRows⟩) (rawResult change.family ⟨parameter, newCap, newRows⟩) := by
  let raw : RawBox source.codes.language source.context d := ⟨parameter, oldCap, oldRows⟩
  let next : RawBox change.codes.language source.context d := ⟨parameter, newCap, newRows⟩
  apply (option_read (fun code => change.iso.forward.value.apply (source.codes.denote code))
    change.codes.denote).mpr
  change (rawResult source raw).map _ = (rawResult change.family next).map _
  have caps : change.codes.denote next.cap = change.codes.denote (change.rawBox raw).cap :=
    cap.symm.trans (change.forward_exact oldCap).symm
  have alternateTarget := rawResult_congr change.family (before := change.rawBox raw) (after := next)
    rfl caps rows.symm
  refine Eq.trans ?_ alternateTarget
  by_cases accepted : raw.check source.codes.projection = true
  · have targetReady := (change.check_box raw).trans accepted
    rw [rawResult, rawResult, dite_eq_left accepted, dite_eq_left targetReady]
    exact congrArg some (change.compose_exact raw ((raw.check_iff _).mp accepted)).symm
  · have targetOff := fun yes => accepted ((change.check_box raw).symm.trans yes)
    rw [rawResult, rawResult, dite_eq_right accepted, dite_eq_right targetOff]
    rfl

mutual

/-- Every heterogeneous core inference, including rejection at a
boundary, is respected by the transport of an entire native derivation. -/
theorem Catalogue.term_infer (catalogue : Catalogue) :
    {original : Family} → {d : Nat} → (term : Term original d) →
    Option.Rel (catalogue original).Matches term.inferCode (catalogue.term term).inferCode
  | original, _, .known field => .some ((catalogue original).forward_exact field.code).symm
  | original, _, .given code => .some ((catalogue original).forward_exact code).symm
  | _, _, .unary rule child => by
    exact map_related (catalogue.term_infer child) (fun _ _ related => unary_matched catalogue rule related)
  | _, _, .binary rule first next => by
    change Option.Rel _
      (first.inferCode.bind fun x => next.inferCode.bind (binaryCode rule x))
      ((catalogue.term first).inferCode.bind fun x =>
        (catalogue.term next).inferCode.bind (binaryCode (catalogue.binary rule) x))
    exact bind_related (catalogue.term_infer first) (fun _ _ firstMatch =>
      bind_related (catalogue.term_infer next) (fun _ _ nextMatch => binary_matched catalogue rule firstMatch nextMatch))
  | original, _, .compose parameter cap sides => by
    change Option.Rel _
      (cap.inferCode.bind fun x => sides.inferCode.bind fun y => rawResult original ⟨parameter, x, y⟩)
      ((catalogue.term cap).inferCode.bind fun x =>
        (catalogue.rows sides).inferCode.bind fun y => rawResult (catalogue original).family ⟨parameter, x, y⟩)
    exact bind_related (catalogue.term_infer cap) (fun _ _ capMatch =>
      bind_related (catalogue.rows_infer sides) (fun _ _ sideMatch =>
        compose_matched (catalogue original) parameter capMatch sideMatch))

theorem Catalogue.rows_infer (catalogue : Catalogue) :
    {original : Family} → {d : Nat} → (rows : Rows original d) →
    Option.Rel (catalogue original).RowsMatch rows.inferCode (catalogue.rows rows).inferCode
  | _, _, .nil => .some rfl
  | original, _, .cons face line tail => by
    change Option.Rel _
      (line.inferCode.bind fun head => tail.inferCode.bind fun rest => some (⟨face, head⟩ :: rest))
      ((catalogue.term line).inferCode.bind fun head => (catalogue.rows tail).inferCode.bind
        fun rest => some (⟨face, head⟩ :: rest))
    refine bind_related (catalogue.term_infer line) fun head translated headMatch =>
      bind_related (catalogue.rows_infer tail) fun rest moved tailMatch => .some ?_
    change (face, (catalogue original).codes.denote ((catalogue original).forward head)) ::
      RecursiveKanJudgements.rowObservations (catalogue original).codes (rest.map (catalogue original).row) =
        (face, (catalogue original).codes.denote translated) ::
          RecursiveKanJudgements.rowObservations (catalogue original).codes moved
    exact (iff_of_eq (List.cons.injEq ..)).mpr ⟨congrArg (face, ·)
      (((catalogue original).forward_exact head).trans headMatch), tailMatch⟩

end


open NestedSystems (Expr Lines Points CheckedTerm PointRow atCharts certify codeSystem finishSystem
  Aligned related_table lineOfChart pointOfChart)
open LocalSystems (System Branch)
open BoundSides (Profile profileDimension)
open GeneratedGuard (clampClause)

private abbrev Change.CheckedMatches (change : Change source) (before : CheckedTerm source d)
    (after : CheckedTerm change.family d) : Prop :=
  change.Matches before.code after.code

private def Change.PointMatches (change : Change source) (before : PointRow source d)
    (after : PointRow change.family d) : Prop :=
  before.guard = after.guard ∧ change.CheckedMatches before.result after.result

private theorem rejected_certify (term : Term original d) (missed : term.inferCode = none) :
    certify term = none := by
  unfold certify
  split
  · rfl
  · rename_i found ready
    rw [missed] at ready
    contradiction

private theorem infer_to_certify (change : Change source) {old : Term source d} {new : Term change.family d}
    (related : Option.Rel change.Matches old.inferCode new.inferCode) :
    Option.Rel change.CheckedMatches (certify old) (certify new) := by
  cases oldRead : old.inferCode <;> cases newRead : new.inferCode
  · rw [rejected_certify old oldRead, rejected_certify new newRead]
    exact .none
  · simp [oldRead, newRead] at related
  · simp [oldRead, newRead] at related
  · rw [NestedSystems.OpenPrograms.certify_code oldRead, NestedSystems.OpenPrograms.certify_code newRead]
    rw [oldRead, newRead] at related
    have codeMatch := Option.rel_some_some.mp related
    exact .some codeMatch

private theorem certifyUnary {first target : Family} (rule : Unary first target)
    {a : CheckedTerm first d} {b : CheckedTerm (catalogue first).family d}
    (same : (catalogue first).CheckedMatches a b) :
    Option.Rel (catalogue target).CheckedMatches (certify (.unary rule a.program))
      (certify (.unary (catalogue.unary rule) b.program)) := by
  apply infer_to_certify
  rw [Term.inferCode, Term.inferCode, a.accepted, b.accepted]
  exact .some (unary_matched catalogue rule same)

private theorem certifyCoerce (change : Change source) (value : CheckedTerm source d) :
    Option.Rel change.CheckedMatches (some value) (certify (.unary change.forwardRule value.program)) := by
  have ready : (Term.unary change.forwardRule value.program).inferCode =
      some (change.forward value.code) := by
    simp only [Term.inferCode, value.accepted, Change.forwardRule]
    rfl
  rw [NestedSystems.OpenPrograms.certify_code ready]
  exact .some (change.forward_exact value.code).symm

private theorem certifyBinary {first next target : Family} (rule : Binary first next target)
    {a : CheckedTerm first d} {b : CheckedTerm (catalogue first).family d}
    {l : CheckedTerm next d} {r : CheckedTerm (catalogue next).family d}
    (leftMatch : (catalogue first).CheckedMatches a b)
    (rightMatch : (catalogue next).CheckedMatches l r) :
    Option.Rel (catalogue target).CheckedMatches (certify (.binary rule a.program l.program))
      (certify (.binary (catalogue.binary rule) b.program r.program)) := by
  apply infer_to_certify
  simp only [Term.inferCode, a.accepted, b.accepted, l.accepted, r.accepted]
  exact binary_matched catalogue rule leftMatch rightMatch

private abbrev Change.WallMatches (change : Change source) (left : Rows source d) (right : Rows change.family d) :=
  Option.Rel change.RowsMatch left.inferCode right.inferCode

private theorem certifyComposition (change : Change source) (parameter : source.context.Code (d+1))
    {a : CheckedTerm source d} {b : CheckedTerm change.family d}
    {oldRows : Rows source d} {newRows : Rows change.family d}
    (cap : change.CheckedMatches a b) (wall : change.WallMatches oldRows newRows) :
    Option.Rel change.CheckedMatches (certify (.compose parameter a.program oldRows))
      (certify (.compose parameter b.program newRows)) := by
  apply infer_to_certify
  simp only [Term.inferCode, a.accepted, b.accepted]
  change Option.Rel _
    (oldRows.inferCode.bind (fun rows => rawResult source ⟨parameter, a.code, rows⟩))
    (newRows.inferCode.bind (fun rows => rawResult change.family ⟨parameter, b.code, rows⟩))
  exact bind_related wall (fun _ _ paired => compose_matched change parameter cap paired)

private theorem Change.restrict_matched (change : Change source) {first : source.Code d} {next : change.family.Code d}
    (same : change.Matches first next) (sub : CubeSub d e) :
    change.Matches (source.codes.rename first sub) (change.codes.rename next sub) := by
  unfold Change.Matches at same ⊢
  rw [source.codes.rename_denote, change.codes.rename_denote, ← same]
  exact (change.iso.forward.value.natural _ sub).symm

private theorem counterpart_front {R : α → β → Prop} {left : List α} {right : List β}
    (pairs : Aligned R left right) {value : α} (listed : value ∈ left) :
    ∃ candidate ∈ right, R value candidate := by
  induction pairs with
  | nil => contradiction
  | @cons x y rest tail head _ ih =>
    rcases List.mem_cons.mp listed with rfl | there
    · exact ⟨y, List.mem_cons_self, head⟩
    · obtain ⟨candidate, found, matched⟩ := ih there
      exact ⟨candidate, List.mem_cons_of_mem _ found, matched⟩

private theorem aligned_flip {R : α → β → Prop} {left : List α} {right : List β}
    (pairs : Aligned R left right) : Aligned (fun b a => R a b) right left := by
  induction pairs with
  | nil => exact .nil
  | cons first _ rest => exact .cons first rest

private theorem align_find {R : α → β → Prop} {left : List α} {right : List β}
    (pairs : Aligned R left right) (testLeft : α → Bool) (testRight : β → Bool)
    (agrees : ∀ {a b}, R a b → testLeft a = testRight b) :
    Option.Rel R (left.find? testLeft) (right.find? testRight) := by
  induction pairs with
  | nil => exact .none
  | @cons a b left right h _ rec =>
    rw [List.find?_cons, List.find?_cons, agrees h]
    cases testRight b
    · exact rec
    · exact .some h

private theorem base_over (change : Change source) {c : source.Code d} {n : change.family.Code d}
    (same : change.Matches c n) :
    source.type.family.projection.apply (source.codes.denote c) =
      change.type.family.projection.apply (change.codes.denote n) := by
  rw [← same]
  exact (change.iso.forward.over _).symm

private theorem point_system_valid (change : Change source) (parameter : source.context.Code d)
    {old : List (PointRow source d)} {new : List (PointRow change.family d)}
    (rows : Aligned change.PointMatches old new) :
    (codeSystem parameter old).Valid ↔ (codeSystem (family := change.family) parameter new).Valid := by
  constructor
  · intro valid
    let maps := aligned_flip rows
    constructor
    · intro branch member e sub active
      obtain ⟨line, listed, rfl⟩ := List.mem_map.mp member
      obtain ⟨orig, inOld, guard, reads⟩ := counterpart_front maps listed
      let input : Branch source d := ⟨orig.guard, .given orig.result.code⟩
      have onOld : (Extent.formula orig.guard).holds sub := guard.symm ▸ active
      obtain ⟨code, read, exactBase⟩ := valid.over input (List.mem_map_of_mem inOld) sub onOld
      change some (source.codes.rename orig.result.code sub) = some code at read
      rw [← Option.some.inj read] at exactBase
      exact ⟨_, rfl, (base_over change (change.restrict_matched reads sub)).symm.trans exactBase⟩
    · intro l lIn r rIn e sub atL atR
      obtain ⟨line, listed, rfl⟩ := List.mem_map.mp lIn
      obtain ⟨last, found, rfl⟩ := List.mem_map.mp rIn
      obtain ⟨before, inOld, left, readLeft⟩ := counterpart_front maps listed
      obtain ⟨after, inRows, right, readRight⟩ := counterpart_front maps found
      let l : Branch source d := ⟨before.guard, .given before.result.code⟩
      let r : Branch source d := ⟨after.guard, .given after.result.code⟩
      have onLeft : (Extent.formula before.guard).holds sub := left.symm ▸ atL
      have onRight : (Extent.formula after.guard).holds sub := right.symm ▸ atR
      obtain ⟨c, n, readFirst, readNext, agrees⟩ := valid.overlap l (List.mem_map_of_mem inOld)
        r (List.mem_map_of_mem inRows) sub onLeft onRight
      change some (source.codes.rename before.result.code sub) = some c at readFirst
      change some (source.codes.rename after.result.code sub) = some n at readNext
      rw [← Option.some.inj readFirst, ← Option.some.inj readNext] at agrees
      refine ⟨_, _, rfl, rfl, ?_⟩
      exact ((change.restrict_matched readLeft sub).symm.trans
        (congrArg change.iso.forward.value.apply agrees)).trans (change.restrict_matched readRight sub)
  · intro valid
    constructor
    · intro branch member e sub active
      obtain ⟨line, listed, rfl⟩ := List.mem_map.mp member
      obtain ⟨orig, inNew, guard, reads⟩ := counterpart_front rows listed
      let input : Branch change.family d := ⟨orig.guard, .given orig.result.code⟩
      have onNew : (Extent.formula orig.guard).holds sub := guard ▸ active
      obtain ⟨code, read, exactBase⟩ := valid.over input (List.mem_map_of_mem inNew) sub onNew
      change some (change.codes.rename orig.result.code sub) = some code at read
      rw [← Option.some.inj read] at exactBase
      exact ⟨_, rfl, (base_over change (change.restrict_matched reads sub)).trans exactBase⟩
    · intro l lIn r rIn e sub atL atR
      obtain ⟨line, listed, rfl⟩ := List.mem_map.mp lIn
      obtain ⟨last, found, rfl⟩ := List.mem_map.mp rIn
      obtain ⟨before, inNew, left, readLeft⟩ := counterpart_front rows listed
      obtain ⟨after, inRows, right, readRight⟩ := counterpart_front rows found
      let l : Branch change.family d := ⟨before.guard, .given before.result.code⟩
      let r : Branch change.family d := ⟨after.guard, .given after.result.code⟩
      have onLeft : (Extent.formula before.guard).holds sub := left ▸ atL
      have onRight : (Extent.formula after.guard).holds sub := right ▸ atR
      obtain ⟨c, n, readFirst, readNext, agrees⟩ := valid.overlap l (List.mem_map_of_mem inNew)
        r (List.mem_map_of_mem inRows) sub onLeft onRight
      change some (change.codes.rename before.result.code sub) = some c at readFirst
      change some (change.codes.rename after.result.code sub) = some n at readNext
      rw [← Option.some.inj readFirst, ← Option.some.inj readNext] at agrees
      refine ⟨_, _, rfl, rfl, change.forward_injective ?_⟩
      exact ((change.restrict_matched readLeft sub).trans agrees).trans
        (change.restrict_matched readRight sub).symm

private theorem finishMatched (change : Change source) (parameter : source.context.Code d)
    {old : List (PointRow source d)} {new : List (PointRow change.family d)}
    (rows : Aligned change.PointMatches old new) :
    Option.Rel change.CheckedMatches (finishSystem parameter old) (finishSystem (family := change.family) parameter new) := by
  have check : (codeSystem parameter old).check = (codeSystem (family := change.family) parameter new).check := by
    apply Bool.eq_iff_iff.mpr
    rw [System.check_iff, System.check_iff]
    exact point_system_valid change parameter rows
  let probe := fun guard : Dimension d => (.face guard : GeneratedGuard d).check CubeSub.identity
  change Option.Rel _
    (if (codeSystem parameter old).check then (old.find? (fun row => probe row.guard)).map PointRow.result else none)
    (if (codeSystem (family := change.family) parameter new).check then (new.find? (fun row => probe row.guard)).map PointRow.result else none)
  rw [check]
  split
  · exact map_related (align_find rows _ _ (fun pair => congrArg probe pair.1)) (fun _ _ pair => pair.2)
  · exact .none

private theorem foldLinesMatched (change : Change source)
    {old : List (Profile d × CheckedTerm source (d+1))}
    {new : List (Profile d × CheckedTerm change.family (d+1))}
    (paired : Aligned (fun left right => left.1 = right.1 ∧ change.CheckedMatches left.2 right.2) old new)
    {tail : Rows source d} {next : Rows change.family d} (tails : change.WallMatches tail next) :
    change.WallMatches (old.foldr lineOfChart tail) (new.foldr lineOfChart next) := by
  induction paired with
  | nil => exact tails
  | @cons a b before after head _ ih =>
    obtain ⟨guard, matchesCode⟩ := head
    unfold Change.WallMatches at ih ⊢
    rw [List.foldr_cons, List.foldr_cons, lineOfChart, lineOfChart, Rows.inferCode, Rows.inferCode,
      a.2.accepted, b.2.accepted]
    change Option.Rel _
      ((before.foldr lineOfChart tail).inferCode.bind fun original =>
        some (⟨profileDimension a.1, a.2.code⟩ :: original))
      ((after.foldr lineOfChart next).inferCode.bind fun newer =>
        some (⟨profileDimension b.1, b.2.code⟩ :: newer))
    refine bind_related ih fun left right tailMatched => .some ?_
    change (profileDimension a.1, change.codes.denote (change.forward a.2.code)) ::
      RecursiveKanJudgements.rowObservations change.codes (left.map change.row) =
        (profileDimension b.1, change.codes.denote b.2.code) ::
          RecursiveKanJudgements.rowObservations change.codes right
    exact (iff_of_eq (List.cons.injEq ..)).mpr
      ⟨Prod.ext (congrArg profileDimension guard) ((change.forward_exact a.2.code).trans matchesCode), tailMatched⟩


mutual

/-- Translate already assembled native expressions. Closed core
judgments can be consumed at their checked boundary; every surrounding
constructor is replayed in the new native display. -/
def Catalogue.expr (catalogue : Catalogue) : {original : Family} → {d : Nat} →
    Expr original d → Expr (catalogue original).family d
  | original, _, .ordinary term => .unary (catalogue original).forwardRule (.ordinary term)
  | _, _, .unary rule child => .unary (catalogue.unary rule) (catalogue.expr child)
  | _, _, .binary rule a b => .binary (catalogue.binary rule) (catalogue.expr a) (catalogue.expr b)
  | _, _, .compose base cap walls => .compose base (catalogue.expr cap) (catalogue.lines walls)
  | _, _, .system base branches => .system base (catalogue.points branches)

def Catalogue.lines (catalogue : Catalogue) : {original : Family} → {d : Nat} →
    Lines original d → Lines (catalogue original).family d
  | _, _, .nil => .nil
  | _, _, .cons face body tail => .cons face (catalogue.expr body) (catalogue.lines tail)

def Catalogue.points (catalogue : Catalogue) : {original : Family} → {d : Nat} →
    Points original d → Points (catalogue original).family d
  | _, _, .nil => .nil
  | _, _, .cons face body tail => .cons face (catalogue.expr body) (catalogue.points tail)

end

mutual

/-- The relayed open-system syntax is exact at arbitrary signed
generalized cubes, including local acceptance on a guarded side. -/
theorem Catalogue.expr_elaborate (catalogue : Catalogue) :
    {original : Family} → {d e : Nat} → (body : Expr original d) → (sub : CubeSub d e) →
    Option.Rel (catalogue original).CheckedMatches (body.elaborate sub) ((catalogue.expr body).elaborate sub)
  | original, _, _, .ordinary term, sub => by
    change Option.Rel _ (certify (RecursiveMasks.lower term sub))
      ((certify (RecursiveMasks.lower term sub)).bind fun value =>
        certify (.unary (catalogue original).forwardRule value.program))
    cases certify (RecursiveMasks.lower term sub) with
    | none => exact .none
    | some value => exact certifyCoerce (catalogue original) value
  | _, _, _, .unary rule body, sub => by
    exact bind_related (catalogue.expr_elaborate body sub) (fun _ _ related => certifyUnary catalogue rule related)
  | _, _, _, .binary rule first next, sub => by
    exact bind_related (catalogue.expr_elaborate first sub) (fun _ _ left =>
      bind_related (catalogue.expr_elaborate next sub) (fun _ _ right => certifyBinary catalogue rule left right))
  | original, _, _, .compose base cap walls, sub => by
    exact bind_related (catalogue.expr_elaborate cap sub) fun _ _ capRead =>
      bind_related (catalogue.lines_elaborate walls sub) fun _ _ wallRead =>
      certifyComposition (catalogue original) (original.context.rename base sub.lift) capRead wallRead
  | original, _, _, .system base branches, sub => by
    exact bind_related (catalogue.points_elaborate branches sub) fun _ _ paired =>
      finishMatched (catalogue original) (original.context.rename base sub) paired

theorem Catalogue.lines_elaborate (catalogue : Catalogue) :
    {original : Family} → {d e : Nat} → (walls : Lines original d) → (sub : CubeSub d e) →
    Option.Rel (catalogue original).WallMatches (walls.elaborate sub) ((catalogue.lines walls).elaborate sub)
  | _, _, _, .nil, _ => .some (.some rfl)
  | original, _, _, .cons guard line tail, sub => by
    have table := related_table (charts := FaceCharts.canonical (guard.subst sub))
      (fun chart => line.elaborate (sub.thenDo (clampClause chart)).lift)
      (fun chart => (catalogue.expr line).elaborate (sub.thenDo (clampClause chart)).lift)
      (fun chart _ => catalogue.expr_elaborate line (sub.thenDo (clampClause chart)).lift)
    exact bind_related table fun _ _ front =>
      bind_related (catalogue.lines_elaborate tail sub) fun _ _ rest =>
      .some (foldLinesMatched (catalogue original) front rest)

theorem Catalogue.points_elaborate (catalogue : Catalogue) :
    {original : Family} → {d e : Nat} → (branches : Points original d) → (sub : CubeSub d e) →
    Option.Rel (Aligned (catalogue original).PointMatches) (branches.elaborate sub)
      ((catalogue.points branches).elaborate sub)
  | _, _, _, .nil, _ => .some .nil
  | _, _, _, .cons guard point tail, sub => by
    have table := related_table (charts := FaceCharts.canonical (guard.subst sub))
      (fun chart => point.elaborate (sub.thenDo (clampClause chart)))
      (fun chart => (catalogue.expr point).elaborate (sub.thenDo (clampClause chart)))
      (fun chart _ => catalogue.expr_elaborate point (sub.thenDo (clampClause chart)))
    exact bind_related table fun _ _ front =>
      bind_related (catalogue.points_elaborate tail sub) fun _ _ rest =>
      .some ((front.maps pointOfChart pointOfChart (fun related =>
        ⟨congrArg profileDimension related.1, related.2⟩)).append rest)

end

theorem Catalogue.expr_infer (catalogue : Catalogue) {original : Family} (body : Expr original d) (sub : CubeSub d e) :
    Option.Rel (catalogue original).Matches (body.inferAt sub) ((catalogue.expr body).inferAt sub) :=
  map_related (catalogue.expr_elaborate body sub) (fun _ _ related => related)


open NestedSystems.OpenPrograms (OpenExpr OpenLines OpenPoints Environment Variable checkedBody)

abbrev Catalogue.context (catalogue : Catalogue) (source : List Family) : List Family :=
  source.map (fun member => (catalogue member).family)

def Catalogue.variable (catalogue : Catalogue) : {Γ : List Family} → {original : Family} →
    Variable Γ original → Variable (catalogue.context Γ) (catalogue original).family
  | _, _, .here => .here
  | _, _, .there older => .there (catalogue.variable older)

mutual

/-- Replay the written derivation in a changed native catalogue. The
ordinary telescope, each face binder, and every explicit cut keep
their positions in the tree. -/
def Catalogue.openExpr (catalogue : Catalogue) : {Γ : List Family} → {original : Family} → {d : Nat} →
    OpenExpr Γ original d → OpenExpr (catalogue.context Γ) (catalogue original).family d
  | _, _, _, .closed expression => .closed (catalogue.expr expression)
  | _, _, _, .var name => .var (catalogue.variable name)
  | _, _, _, .unary rule child => .unary (catalogue.unary rule) (catalogue.openExpr child)
  | _, _, _, .binary rule left right =>
    .binary (catalogue.binary rule) (catalogue.openExpr left) (catalogue.openExpr right)
  | _, _, _, .compose base cap sides => .compose base (catalogue.openExpr cap) (catalogue.openLines sides)
  | _, _, _, .system base branches => .system base (catalogue.openPoints branches)
  | _, _, _, .cut argument body => .cut (catalogue.openExpr argument) (catalogue.openExpr body)

def Catalogue.openLines (catalogue : Catalogue) : {Γ : List Family} → {original : Family} → {d : Nat} →
    OpenLines Γ original d → OpenLines (catalogue.context Γ) (catalogue original).family d
  | _, _, _, .nil => .nil
  | _, _, _, .cons guard line tail => .cons guard (catalogue.openExpr line) (catalogue.openLines tail)

def Catalogue.openPoints (catalogue : Catalogue) : {Γ : List Family} → {original : Family} → {d : Nat} →
    OpenPoints Γ original d → OpenPoints (catalogue.context Γ) (catalogue original).family d
  | _, _, _, .nil => .nil
  | _, _, _, .cons guard point tail => .cons guard (catalogue.openExpr point) (catalogue.openPoints tail)

end

/-- Open inputs agree at every signed cube, including where only one
guarded branch is actually compiled. -/
def Catalogue.EnvironmentsMatch (catalogue : Catalogue) {Γ : List Family}
    (old : Environment Γ d) (new : Environment (catalogue.context Γ) d) : Prop :=
  ∀ {original} (name : Variable Γ original) {e} (sub : CubeSub d e),
    Option.Rel (catalogue original).Matches ((old name).inferAt sub)
      ((new (catalogue.variable name)).inferAt sub)

def Catalogue.environment (catalogue : Catalogue) : (Γ : List Family) →
    Environment Γ d → Environment (catalogue.context Γ) d
  | [], _ => fun name => nomatch name
  | _ :: rest, env => fun name =>
    match name with
    | .here => catalogue.expr (env .here)
    | .there prior => catalogue.environment rest (fun later => env (.there later)) prior

theorem Catalogue.environment_matches (catalogue : Catalogue) (env : Environment Γ d) :
    catalogue.EnvironmentsMatch env (catalogue.environment Γ env) := by
  intro original name e sub
  induction name with
  | here => exact catalogue.expr_infer (env .here) sub
  | there old ih => exact ih (fun name => env (.there name))

private theorem matched_elaboration (change : Change source) {old : Expr source d} {new : Expr change.family f}
    (first : CubeSub d e) (next : CubeSub f e)
    (compared : Option.Rel change.Matches (old.inferAt first) (new.inferAt next)) :
    Option.Rel change.CheckedMatches (old.elaborate first) (new.elaborate next) := by
  cases a : old.elaborate first <;> cases b : new.elaborate next <;>
    simp only [Expr.inferAt, a, b, Option.map_some, Option.map_none] at compared
  · exact .none
  · exact False.elim (Option.not_rel_none_some compared)
  · exact False.elim (Option.not_rel_some_none compared)
  · have code := Option.rel_some_some.mp compared
    exact .some code

private theorem environment_reindex (catalogue : Catalogue) {Γ : List Family}
    {old : Environment Γ d} {new : Environment (catalogue.context Γ) d} (same : catalogue.EnvironmentsMatch old new)
    (change : CubeSub d f) : catalogue.EnvironmentsMatch (old.reindex change) (new.reindex change) := by
  intro original name e sub
  let transport := (catalogue original).iso.forward.value.apply (d := e)
  apply (option_read (fun c => transport (original.codes.denote c)) (catalogue original).codes.denote).mpr
  have earlier := congrArg (Option.map transport) ((old name).inferAt_after_reindex change sub)
  rw [Option.map_map, Option.map_map] at earlier
  exact earlier.trans (((option_read (fun c => transport (original.codes.denote c))
    (catalogue original).codes.denote).mp (same name (change.thenDo sub))).trans
      (((new (catalogue.variable name)).inferAt_after_reindex change sub).symm))

private theorem checkCut {argument target : Family}
    (a : CheckedTerm argument d) (b : CheckedTerm (catalogue argument).family d)
    {l : CheckedTerm target d} {r : CheckedTerm (catalogue target).family d}
    (related : (catalogue target).CheckedMatches l r) :
    Option.Rel (catalogue target).CheckedMatches
      (certify (.binary (checkedBody argument target) a.program l.program))
      (certify (.binary (checkedBody (catalogue argument).family (catalogue target).family) b.program r.program)) := by
  apply infer_to_certify
  simp only [Term.inferCode, a.accepted, b.accepted, l.accepted, r.accepted, checkedBody]
  exact .some related

mutual

/-- Transport every accepted open derivation to the changed native
displays. Rejection is reflected. The theorem includes signed rechecking
inside whole lines, guarded systems and both sides of ordinary cuts. -/
theorem Catalogue.open_elaborate (catalogue : Catalogue) :
    {Γ : List Family} → {original : Family} → {d e : Nat} → (term : OpenExpr Γ original d) →
    {old : Environment Γ d} → {new : Environment (catalogue.context Γ) d} →
    catalogue.EnvironmentsMatch old new → (probe : CubeSub d e) →
    Option.Rel (catalogue original).CheckedMatches ((term.instantiate old).elaborate probe)
      (((catalogue.openExpr term).instantiate new).elaborate probe)
  | _, _, _, _, .closed body, _, _, _, probe => catalogue.expr_elaborate body probe
  | _, original, _, _, .var name, _, _, contexts, probe =>
    matched_elaboration (catalogue original) probe probe (contexts name probe)
  | _, _, _, _, .unary rule child, _, _, contexts, probe => by
    exact bind_related (catalogue.open_elaborate child contexts probe) (fun _ _ same => certifyUnary catalogue rule same)
  | _, _, _, _, .binary rule left right, _, _, contexts, probe => by
    exact bind_related (catalogue.open_elaborate left contexts probe) (fun _ _ a =>
      bind_related (catalogue.open_elaborate right contexts probe) (fun _ _ b => certifyBinary catalogue rule a b))
  | _, original, _, _, .compose base cap walls, _, _, contexts, probe => by
    exact bind_related (catalogue.open_elaborate cap contexts probe) fun _ _ storedCap =>
      bind_related (catalogue.open_lines_elaborate walls contexts probe) fun _ _ storedWall =>
      certifyComposition (catalogue original) (original.context.rename base probe.lift) storedCap storedWall
  | _, original, _, _, .system base points, _, _, contexts, probe => by
    exact bind_related (catalogue.open_points_elaborate points contexts probe) fun _ _ storedPoints =>
      finishMatched (catalogue original) (original.context.rename base probe) storedPoints
  | _, _, _, _, .cut argument body, old, new, contexts, probe => by
    let earlier := argument.instantiate old
    let later := (catalogue.openExpr argument).instantiate new
    have extended : catalogue.EnvironmentsMatch (old.extend earlier) (new.extend later) := by
      intro original name e sub
      cases name with
      | here =>
        exact map_related (catalogue.open_elaborate argument contexts sub) (fun _ _ equal => equal)
      | there prior => exact contexts prior sub
    exact bind_related (catalogue.open_elaborate argument contexts probe) fun a b _ =>
      bind_related (catalogue.open_elaborate body extended probe) fun _ _ related =>
      checkCut catalogue a b related

theorem Catalogue.open_lines_elaborate (catalogue : Catalogue) :
    {Γ : List Family} → {original : Family} → {d e : Nat} → (walls : OpenLines Γ original d) →
    {old : Environment Γ d} → {new : Environment (catalogue.context Γ) d} →
    catalogue.EnvironmentsMatch old new → (probe : CubeSub d e) →
    Option.Rel (catalogue original).WallMatches ((walls.instantiate old).elaborate probe)
      (((catalogue.openLines walls).instantiate new).elaborate probe)
  | _, _, _, _, .nil, _, _, _, _ => .some (.some rfl)
  | _, original, d, _, .cons guard line tail, old, new, contexts, sub => by
    have related : catalogue.EnvironmentsMatch (old.reindex CubeSub.weaken) (new.reindex CubeSub.weaken) :=
      environment_reindex catalogue contexts (CubeSub.weaken : CubeSub d (d+1))
    have table := related_table (charts := FaceCharts.canonical (guard.subst sub))
      (fun chart => (line.instantiate (old.reindex CubeSub.weaken)).elaborate (sub.thenDo (clampClause chart)).lift)
      (fun chart => ((catalogue.openExpr line).instantiate (new.reindex CubeSub.weaken)).elaborate
        (sub.thenDo (clampClause chart)).lift)
      (fun chart _ => catalogue.open_elaborate line related (sub.thenDo (clampClause chart)).lift)
    exact bind_related table fun _ _ heads =>
      bind_related (catalogue.open_lines_elaborate tail contexts sub) fun _ _ rest =>
      .some (foldLinesMatched (catalogue original) heads rest)

theorem Catalogue.open_points_elaborate (catalogue : Catalogue) :
    {Γ : List Family} → {original : Family} → {d e : Nat} → (points : OpenPoints Γ original d) →
    {old : Environment Γ d} → {new : Environment (catalogue.context Γ) d} →
    catalogue.EnvironmentsMatch old new → (probe : CubeSub d e) →
    Option.Rel (Aligned (catalogue original).PointMatches) ((points.instantiate old).elaborate probe)
      (((catalogue.openPoints points).instantiate new).elaborate probe)
  | _, _, _, _, .nil, _, _, _, _ => .some .nil
  | _, _, _, _, .cons guard point tail, old, new, contexts, sub => by
    have table := related_table (charts := FaceCharts.canonical (guard.subst sub))
      (fun chart => (point.instantiate old).elaborate (sub.thenDo (clampClause chart)))
      (fun chart => ((catalogue.openExpr point).instantiate new).elaborate (sub.thenDo (clampClause chart)))
      (fun chart _ => catalogue.open_elaborate point contexts (sub.thenDo (clampClause chart)))
    exact bind_related table fun _ _ front =>
      bind_related (catalogue.open_points_elaborate tail contexts sub) fun _ _ rest =>
      .some ((front.maps pointOfChart pointOfChart (fun related =>
        ⟨congrArg profileDimension related.1, related.2⟩)).append rest)

end

theorem Catalogue.open_infer (catalogue : Catalogue)
    (term : OpenExpr Γ original d) (old : Environment Γ d) (probe : CubeSub d e) :
    Option.Rel (catalogue original).Matches (term.inferAt old probe)
      ((catalogue.openExpr term).inferAt (catalogue.environment Γ old) probe) :=
  map_related (catalogue.open_elaborate term (catalogue.environment_matches old) probe)
    (fun _ _ same => same)



open NestedSystems.OpenPrograms (Renaming OrdinarySubstitution MixedSubstitution)

mutual
theorem Catalogue.expr_reindex (catalogue : Catalogue) :
    {original : Family} → {d e : Nat} → (term : Expr original d) → (sub : CubeSub d e) →
    catalogue.expr (term.reindex sub) = (catalogue.expr term).reindex sub
  | _, _, _, .ordinary _, _ => rfl
  | _, _, _, .unary _ arg, sub => by simp only [Expr.reindex, Catalogue.expr, catalogue.expr_reindex arg sub]
  | _, _, _, .binary _ first next, sub => by
    simp only [Expr.reindex, Catalogue.expr, catalogue.expr_reindex first sub, catalogue.expr_reindex next sub]
  | _, _, _, .compose _ cap rows, sub => by
    simp only [Expr.reindex, Catalogue.expr, catalogue.expr_reindex cap sub, catalogue.lines_reindex rows sub]
  | _, _, _, .system _ rows, sub => by
    simp only [Expr.reindex, Catalogue.expr, catalogue.points_reindex rows sub]

theorem Catalogue.lines_reindex (catalogue : Catalogue) :
    {original : Family} → {d e : Nat} → (rows : Lines original d) → (sub : CubeSub d e) →
    catalogue.lines (rows.reindex sub) = (catalogue.lines rows).reindex sub
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ line rows, sub => by
    simp only [Lines.reindex, Catalogue.lines, catalogue.expr_reindex line sub.lift, catalogue.lines_reindex rows sub]

theorem Catalogue.points_reindex (catalogue : Catalogue) :
    {original : Family} → {d e : Nat} → (rows : Points original d) → (sub : CubeSub d e) →
    catalogue.points (rows.reindex sub) = (catalogue.points rows).reindex sub
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ point rows, sub => by
    simp only [Points.reindex, Catalogue.points, catalogue.expr_reindex point sub, catalogue.points_reindex rows sub]
end

mutual
theorem Catalogue.open_reindex (catalogue : Catalogue) :
    {Γ : List Family} → {original : Family} → {d e : Nat} → (term : OpenExpr Γ original d) →
    (sub : CubeSub d e) → catalogue.openExpr (term.reindex sub) = (catalogue.openExpr term).reindex sub
  | _, _, _, _, .closed body, sub => by
    simp only [OpenExpr.reindex, Catalogue.openExpr, catalogue.expr_reindex body sub]
  | _, _, _, _, .var _, _ => rfl
  | _, _, _, _, .unary _ arg, sub => by
    simp only [OpenExpr.reindex, Catalogue.openExpr, catalogue.open_reindex arg sub]
  | _, _, _, _, .binary _ first next, sub => by
    simp only [OpenExpr.reindex, Catalogue.openExpr, catalogue.open_reindex first sub, catalogue.open_reindex next sub]
  | _, _, _, _, .compose _ cap rows, sub => by
    simp only [OpenExpr.reindex, Catalogue.openExpr, catalogue.open_reindex cap sub, catalogue.open_lines_reindex rows sub]
  | _, _, _, _, .system _ rows, sub => by
    simp only [OpenExpr.reindex, Catalogue.openExpr, catalogue.open_points_reindex rows sub]
  | _, _, _, _, .cut argument body, sub => by
    simp only [OpenExpr.reindex, Catalogue.openExpr, catalogue.open_reindex argument sub, catalogue.open_reindex body sub]

theorem Catalogue.open_lines_reindex (catalogue : Catalogue) :
    {Γ : List Family} → {original : Family} → {d e : Nat} → (rows : OpenLines Γ original d) →
    (sub : CubeSub d e) → catalogue.openLines (rows.reindex sub) = (catalogue.openLines rows).reindex sub
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons _ line rows, sub => by
    simp only [OpenLines.reindex, Catalogue.openLines, catalogue.open_reindex line sub.lift,
      catalogue.open_lines_reindex rows sub]

theorem Catalogue.open_points_reindex (catalogue : Catalogue) :
    {Γ : List Family} → {original : Family} → {d e : Nat} → (rows : OpenPoints Γ original d) →
    (sub : CubeSub d e) → catalogue.openPoints (rows.reindex sub) = (catalogue.openPoints rows).reindex sub
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons _ point rows, sub => by
    simp only [OpenPoints.reindex, Catalogue.openPoints, catalogue.open_reindex point sub,
      catalogue.open_points_reindex rows sub]
end

private abbrev NamesMatch (catalogue : Catalogue) {Γ Δ : List Family}
    (before : Renaming Γ Δ) (after : Renaming (catalogue.context Γ) (catalogue.context Δ)) :=
  ∀ {original} (x : Variable Γ original), catalogue.variable (before x) = after (catalogue.variable x)

mutual
private theorem Catalogue.open_rename (catalogue : Catalogue) :
    {Γ Δ : List Family} → {original : Family} → {d : Nat} → (term : OpenExpr Γ original d) →
    {before : Renaming Γ Δ} → {after : Renaming (catalogue.context Γ) (catalogue.context Δ)} →
      NamesMatch catalogue before after →
      catalogue.openExpr (term.renameVars before) = (catalogue.openExpr term).renameVars after
  | _, _, _, _, .closed _, _, _, _ => rfl
  | _, _, _, _, .var x, _, _, same => congrArg OpenExpr.var (same x)
  | _, _, _, _, .unary _ arg, _, _, same => by
    simp only [OpenExpr.renameVars, Catalogue.openExpr, catalogue.open_rename arg same]
  | _, _, _, _, .binary _ first next, _, _, same => by
    simp only [OpenExpr.renameVars, Catalogue.openExpr, catalogue.open_rename first same, catalogue.open_rename next same]
  | _, _, _, _, .compose _ cap rows, _, _, same => by
    simp only [OpenExpr.renameVars, Catalogue.openExpr, catalogue.open_rename cap same, catalogue.lines_rename rows same]
  | _, _, _, _, .system _ rows, _, _, same => by
    simp only [OpenExpr.renameVars, Catalogue.openExpr, catalogue.points_rename rows same]
  | _, _, _, _, @OpenExpr.cut _ binder _ _ argument body, before, after, same => by
    have lifted : NamesMatch catalogue (before.lift binder) (after.lift (catalogue binder).family) := by
      intro _ name
      cases name with
      | here => rfl
      | there x => exact congrArg Variable.there (same x)
    simp only [OpenExpr.renameVars, Catalogue.openExpr, catalogue.open_rename argument same,
      catalogue.open_rename body lifted]

private theorem Catalogue.lines_rename (catalogue : Catalogue) :
    {Γ Δ : List Family} → {original : Family} → {d : Nat} → (rows : OpenLines Γ original d) →
    {before : Renaming Γ Δ} → {after : Renaming (catalogue.context Γ) (catalogue.context Δ)} →
      NamesMatch catalogue before after →
      catalogue.openLines (rows.renameVars before) = (catalogue.openLines rows).renameVars after
  | _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, .cons _ head tail, _, _, same => by
    simp only [OpenLines.renameVars, Catalogue.openLines, catalogue.open_rename head same, catalogue.lines_rename tail same]

private theorem Catalogue.points_rename (catalogue : Catalogue) :
    {Γ Δ : List Family} → {original : Family} → {d : Nat} → (rows : OpenPoints Γ original d) →
    {before : Renaming Γ Δ} → {after : Renaming (catalogue.context Γ) (catalogue.context Δ)} →
      NamesMatch catalogue before after →
      catalogue.openPoints (rows.renameVars before) = (catalogue.openPoints rows).renameVars after
  | _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, .cons _ head tail, _, _, same => by
    simp only [OpenPoints.renameVars, Catalogue.openPoints, catalogue.open_rename head same, catalogue.points_rename tail same]
end

private abbrev AssignmentsMatch (catalogue : Catalogue) {Γ Δ : List Family}
    (before : OrdinarySubstitution Γ Δ d) (after : OrdinarySubstitution (catalogue.context Γ) (catalogue.context Δ) d) :=
  ∀ {original} (x : Variable Γ original), catalogue.openExpr (before x) = after (catalogue.variable x)

def Catalogue.ordinary (catalogue : Catalogue) : (Γ : List Family) → {Δ : List Family} →
    OrdinarySubstitution Γ Δ d → OrdinarySubstitution (catalogue.context Γ) (catalogue.context Δ) d
  | [], _, _ => fun name => nomatch name
  | _ :: rest, _, assign => fun name =>
    match name with
    | .here => catalogue.openExpr (assign .here)
    | .there prior => catalogue.ordinary rest (fun old => assign (.there old)) prior

private theorem Catalogue.assignments_match (catalogue : Catalogue) (assign : OrdinarySubstitution Γ Δ d) :
    AssignmentsMatch catalogue assign (catalogue.ordinary Γ assign) := by
  intro original name
  induction name with
  | here => rfl
  | there old ih => exact ih (fun x => assign (.there x))

mutual
private theorem Catalogue.open_subst (catalogue : Catalogue) :
    {Γ Δ : List Family} → {original : Family} → {d : Nat} → (term : OpenExpr Γ original d) →
    {before : OrdinarySubstitution Γ Δ d} →
    {after : OrdinarySubstitution (catalogue.context Γ) (catalogue.context Δ) d} →
    AssignmentsMatch catalogue before after →
    catalogue.openExpr (term.substVars before) = (catalogue.openExpr term).substVars after
  | _, _, _, _, .closed _, _, _, _ => rfl
  | _, _, _, _, .var x, _, _, same => same x
  | _, _, _, _, .unary _ arg, _, _, same => by
    simp only [OpenExpr.substVars, Catalogue.openExpr, catalogue.open_subst arg same]
  | _, _, _, _, .binary _ first next, _, _, same => by
    simp only [OpenExpr.substVars, Catalogue.openExpr, catalogue.open_subst first same, catalogue.open_subst next same]
  | _, _, _, _, .compose _ cap rows, _, _, same => by
    simp only [OpenExpr.substVars, Catalogue.openExpr, catalogue.open_subst cap same, catalogue.lines_subst rows same]
  | _, _, _, _, .system _ rows, _, _, same => by
    simp only [OpenExpr.substVars, Catalogue.openExpr, catalogue.points_subst rows same]
  | _, Δ, _, _, @OpenExpr.cut _ binder _ _ argument body, before, after, same => by
    have extended : AssignmentsMatch catalogue (before.lift binder) (after.lift (catalogue binder).family) := by
      intro _ name
      cases name with
      | here => rfl
      | there x =>
        simp only [OrdinarySubstitution.lift, Catalogue.variable]
        rw [catalogue.open_rename (before x) (before := Renaming.shift Δ binder)
          (after := Renaming.shift (catalogue.context Δ) (catalogue binder).family) (fun _ => rfl), same x]
    simp only [OpenExpr.substVars, Catalogue.openExpr, catalogue.open_subst argument same,
      catalogue.open_subst body extended]

private theorem Catalogue.lines_subst (catalogue : Catalogue) :
    {Γ Δ : List Family} → {original : Family} → {d : Nat} → (rows : OpenLines Γ original d) →
    {before : OrdinarySubstitution Γ Δ d} →
    {after : OrdinarySubstitution (catalogue.context Γ) (catalogue.context Δ) d} →
    AssignmentsMatch catalogue before after →
    catalogue.openLines (rows.substVars before) = (catalogue.openLines rows).substVars after
  | _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, .cons _ head tail, before, after, same => by
    have extended : AssignmentsMatch catalogue before.weakenDimension after.weakenDimension := by
      intro _ name
      change catalogue.openExpr ((before name).reindex CubeSub.weaken) =
        (after (catalogue.variable name)).reindex CubeSub.weaken
      rw [catalogue.open_reindex, same name]
    simp only [OpenLines.substVars, Catalogue.openLines, catalogue.open_subst head extended,
      catalogue.lines_subst tail same]

private theorem Catalogue.points_subst (catalogue : Catalogue) :
    {Γ Δ : List Family} → {original : Family} → {d : Nat} → (rows : OpenPoints Γ original d) →
    {before : OrdinarySubstitution Γ Δ d} →
    {after : OrdinarySubstitution (catalogue.context Γ) (catalogue.context Δ) d} →
    AssignmentsMatch catalogue before after →
    catalogue.openPoints (rows.substVars before) = (catalogue.openPoints rows).substVars after
  | _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, .cons _ head tail, _, _, same => by
    simp only [OpenPoints.substVars, Catalogue.openPoints, catalogue.open_subst head same,
      catalogue.points_subst tail same]
end

def Catalogue.mixed (catalogue : Catalogue) (sub : MixedSubstitution Γ Δ d e) :
    MixedSubstitution (catalogue.context Γ) (catalogue.context Δ) d e :=
  ⟨sub.cube, catalogue.ordinary Γ sub.ordinary⟩

/-- Transport commutes literally with mixed substitution on written
derivations, including lifted ordinary and composition binders. -/
theorem Catalogue.open_mixed (catalogue : Catalogue) (term : OpenExpr Γ original d)
    (sub : MixedSubstitution Γ Δ d e) :
    catalogue.openExpr (sub.act term) = (catalogue.mixed sub).act (catalogue.openExpr term) := by
  unfold MixedSubstitution.act Catalogue.mixed
  rw [catalogue.open_subst (term.reindex sub.cube) (catalogue.assignments_match sub.ordinary),
    catalogue.open_reindex]

/-- Source and transported derivations decide the same acceptance and
return the same actual value after the chosen presentation isomorphism. -/
theorem Catalogue.open_read (catalogue : Catalogue)
    (term : OpenExpr Γ original d) (env : Environment Γ d) (probe : CubeSub d e) :
    (term.inferAt env probe).map (fun code =>
      (catalogue original).iso.forward.value.apply (original.codes.denote code)) =
    ((catalogue.openExpr term).inferAt (catalogue.environment Γ env) probe).map
      (catalogue original).codes.denote :=
  (option_read _ _).mp (catalogue.open_infer term env probe)

/-- Accepted open source and translated source both have a cut-free
normal code, related by the actual native type conversion. -/
theorem Catalogue.open_normal (catalogue : Catalogue)
    (term : OpenExpr Γ original d) (env : Environment Γ d) (probe : CubeSub d e)
    {code : original.Code e} (accepted : term.inferAt env probe = some code) :
    ∃ targetCode, term.normalAt env probe = some (.given code) ∧
      (catalogue.openExpr term).normalAt (catalogue.environment Γ env) probe = some (.given targetCode) ∧
      (catalogue original).Matches code targetCode := by
  have observed := catalogue.open_infer term env probe
  rw [accepted] at observed
  cases target : (catalogue.openExpr term).inferAt (catalogue.environment Γ env) probe with
  | none =>
    rw [target] at observed
    exact False.elim (Option.not_rel_some_none observed)
  | some targetCode =>
    rw [target] at observed
    exact ⟨targetCode, (term.normalAt_exact env probe accepted).1,
      ((catalogue.openExpr term).normalAt_exact (catalogue.environment Γ env) probe target).1,
      Option.rel_some_some.mp observed⟩

end NatCubical.Glue.Sections.ComposedKanInference.NativePresentation
