import CubicalOpenRussellComposition
import CubicalNativeCircleFilling

namespace NatCubical.Glue.Sections.OpenNativeFilling

open BoundSides (CubeSub Dimension)
open ComposedKanInference (Family Term)
open ComposedKanInference.NestedSystems.OpenPrograms (OpenExpr OpenLines Environment)
open AnnotatedJudgementCheck (RawBox Row)
open OpenRussellComposition (Prepared)
open NativeCircleFilling (fillingRaw fillCode checkedRaw fillingRepresents)
open ReadyCuts (Process Rooted)
open JudgementCompiler (Value ValueAt)

variable {family : Family} {Γ : List Family} {d e f : Nat}

abbrev box (fields : Prepared family d) (base : family.context.Code (d+1)) :=
  fields.rawFor base

def certify (fields : Prepared family d) (base : family.context.Code (d+1))
    (ready : RawBox.Valid family.codes.projection (box fields base)) :
    RawBox.Checked family.codes.projection (box fields base) :=
  (box fields base).certifyWith family.codes.projection
    (((box fields base).check_iff _).mpr ready) fields.cap.derive fields.sides.derive

private def restrictField (field : family.Field d) (sub : CubeSub d e) : family.Field e :=
  ⟨family.codes.rename field.code sub,
    (family.codes.rename_denote field.code sub).symm ▸ field.derive.restricted sub⟩

/-- The fresh zero face shares the actual cap graph. The old faces
use their original graphs, each restricted by the connection map. -/
def fillingDerivations (fields : Prepared family d) (base : family.context.Code (d+1)) :
    ∀ i : Fin (fillingRaw (box fields base)).rows.length,
      Value family.type.family.total (family.codes.denote ((fillingRaw (box fields base)).rows.get i).line) := by
  intro i
  change Fin (fields.sides.rows.map _).length.succ at i
  refine Fin.cases ?_ (fun prior => ?_) i
  · exact (restrictField fields.cap ((CubeSub.weaken : CubeSub d (d+1)).thenDo CubeSub.weaken)).derive
  · let oldIndex : Fin fields.sides.rows.length := ⟨prior.val, by simpa only [List.length_map] using prior.isLt⟩
    let old : family.Field (d+1) :=
      ⟨(fields.sides.rows.get oldIndex).line, fields.sides.derive oldIndex⟩
    change Value family.type.family.total
      (family.codes.denote (((fields.sides.rows.map _).get prior).line))
    simp only [List.get_eq_getElem, List.getElem_map]
    exact (restrictField old (Connection.diagonal d)).derive

abbrev validatedFilling (fields : Prepared family d) (base : family.context.Code (d+1))
    (ready : RawBox.Valid family.codes.projection (box fields base)) :
    RawBox.Valid family.codes.projection (fillingRaw (box fields base)) :=
  (fillingRepresents (box fields base) (checkedRaw _ ready)).valid

def filledChecked (fields : Prepared family d) (base : family.context.Code (d+1))
    (ready : RawBox.Valid family.codes.projection (box fields base)) :
    RawBox.Checked family.codes.projection (fillingRaw (box fields base)) :=
  (fillingRaw (box fields base)).certifyWith family.codes.projection
    (((fillingRaw (box fields base)).check_iff _).mpr (validatedFilling fields base ready))
    (restrictField fields.cap CubeSub.weaken).derive (fillingDerivations fields base)

def graph (fields : Prepared family d) (base : family.context.Code (d+1))
    (ready : RawBox.Valid family.codes.projection (box fields base)) :
    Rooted (ValueAt (family.codes.denote (fillCode (box fields base) ready))) :=
  let checked := filledChecked fields base ready
  let plain := checkedRaw (fillingRaw (box fields base)) (validatedFilling fields base ready)
  let identified := (CheckedBoxComparison.compare_iff_box plain checked).mp
    ((CheckedBoxComparison.compare_iff_box plain plain).mpr rfl)
  let exactCode := (family.kernel.result_exact _ (validatedFilling fields base ready)).trans
    (family.type.kan.compose_equal identified _ _)
  ((exactCode.symm ▸ checked.compose family.type.kan) :
    Value family.type.family.total _).compile

theorem graph_exact (fields : Prepared family d) (base : family.context.Code (d+1))
    (ready : RawBox.Valid family.codes.projection (box fields base)) :
    (graph fields base ready).canonical.val = family.type.kan.cchmFilling.fill
      (certify fields base ready).box (certify fields base ready).allowed := by
  let old := checkedRaw (box fields base) ready
  let checked := certify fields base ready
  have boxes := (CheckedBoxComparison.compare_iff_box old checked).mp
    ((CheckedBoxComparison.compare_iff_box old old).mpr rfl)
  exact (graph fields base ready).canonical.property.trans
    ((NativeCircleFilling.fillCode_exact (box fields base) ready).trans
      (family.type.kan.cchmFilling.fill_equal boxes _ _))

def storedTerm (fields : Prepared family d) (base : family.context.Code (d+1))
    (ready : RawBox.Valid family.codes.projection (box fields base)) : Term family (d+1) :=
  .known ⟨fillCode (box fields base) ready, .ready (graph fields base ready)⟩

theorem storedTerm_infer (fields : Prepared family d) (base : family.context.Code (d+1))
    (ready : RawBox.Valid family.codes.projection (box fields base)) :
    (storedTerm fields base ready).inferCode = some (fillCode (box fields base) ready) := rfl

theorem graph_boundaries (fields : Prepared family d) (base : family.context.Code (d+1))
    (ready : RawBox.Valid family.codes.projection (box fields base)) :
    let checked := certify fields base ready
    let member := (graph fields base ready).canonical.val
    family.type.family.projection.apply member = checked.box.parameter ∧
      family.restrict member (CubeSub.close false) = checked.box.cap ∧
      family.restrict member (CubeSub.close true) = family.type.kan.compose checked.box checked.allowed ∧
      ∀ {e} (sub : CubeSub d e) (active : checked.box.extent.holds sub),
        family.restrict member sub.lift = checked.box.side.value sub active := by
  dsimp only
  rw [graph_exact]
  let fill := family.type.kan.cchmFilling
  exact ⟨fill.atParameter _ _, fill.lower _ _, fill.upper _ _, fun _ active => fill.onSide _ _ _ active⟩

theorem fillCode_quote (raw : RawBox family.codes.language family.context d)
    (ready : RawBox.Valid family.codes.projection raw) :
    let quoted := FaithfulCodeQuotient.quoteBox raw
    let qReady := (FaithfulCodeQuotient.valid_quote_iff family.codes.projection raw).mpr ready
    fillCode (family := FaithfulCodeQuotient.family family) quoted qReady =
      FaithfulCodeQuotient.quote family.codes.language (fillCode raw ready) := by
  dsimp only
  apply FaithfulCodeQuotient.denote_injective family.codes.language
  let quoted : RawBox (FaithfulCodeQuotient.family family).codes.language (FaithfulCodeQuotient.family family).context d :=
    FaithfulCodeQuotient.quoteBox raw
  let qReady : RawBox.Valid (FaithfulCodeQuotient.family family).codes.projection quoted :=
    (FaithfulCodeQuotient.valid_quote_iff family.codes.projection raw).mpr ready
  let new := checkedRaw (family := FaithfulCodeQuotient.family family) quoted qReady
  let old := checkedRaw raw ready
  have same : new.box = old.box := (FaithfulCodeQuotient.checked_box_quote old new).symm
  exact (NativeCircleFilling.fillCode_exact quoted qReady).trans
    ((family.type.kan.cchmFilling.fill_equal same new.allowed old.allowed).trans
      (NativeCircleFilling.fillCode_exact raw ready).symm)

structure Source (Γ : List Family) (family : Family) (d : Nat) where
  base : family.context.Code (d+1)
  fields : OpenRussellComposition.Source Γ family d

namespace Source

def execute (source : Source Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :
    Process.{0,0} (Option (family.At (e+1))) :=
  let base := family.context.rename source.base sub.lift
  (source.fields.prepare env sub).checkedBind fun fields =>
    if accepted : (box fields base).check family.codes.projection = true then
      .visit (graph fields base (((box fields base).check_iff _).mp accepted)) (fun actual => .done (some actual.val))
    else .done none

noncomputable def readFields (base : family.context.Code (d+1)) (fields : Prepared family d) :
    Option (family.At (d+1)) :=
  if accepted : (box fields base).check family.codes.projection = true then
    let acceptedBox := certify fields base (((box fields base).check_iff _).mp accepted)
    some (family.type.kan.cchmFilling.fill acceptedBox.box acceptedBox.allowed)
  else none

private theorem readFields_agrees (base : family.context.Code (d+1)) {first next : Prepared family d}
    (same : first.Same next) : readFields base first = readFields base next := by
  unfold readFields
  by_cases ready : (box first base).check family.codes.projection = true
  · let checked := certify first base (((box first base).check_iff _).mp ready)
    have cover := same.coverFor checked
    have after : (box next base).check family.codes.projection = true :=
      (cover.check_eq family.codes.projection).symm.trans ready
    rw [dite_eq_left ready, dite_eq_left after]
    apply congrArg some
    apply family.type.kan.cchmFilling.fill_equal
    exact cover.box_eq checked (certify next base _)
  · have missing : ¬ (box next base).check family.codes.projection = true := by
      intro after
      let checked := certify next base (((box next base).check_iff _).mp after)
      exact ready (((same.symm.coverFor checked).check_eq family.codes.projection).symm.trans after)
    rw [dite_eq_right ready, dite_eq_right missing]

private theorem relatedFields (base : family.context.Code (d+1)) {first next : Option (Prepared family d)}
    (same : Option.Rel Prepared.Same first next) :
    first.bind (readFields base) = next.bind (readFields base) := by
  cases same with
  | none => rfl
  | some fields => exact readFields_agrees base fields

theorem execute_lexical (source : Source Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute env sub).run =
      (source.fields.lexical env sub).bind (readFields (family.context.rename source.base sub.lift)) := by
  rw [Process.run_exact, execute, Process.result_checkedBind]
  refine Eq.trans ?_ (relatedFields _ (source.fields.prepare_lexical env sub))
  cases prepared : (source.fields.prepare env sub).result with
  | none => rfl
  | some fields =>
    by_cases ready : (box fields (family.context.rename source.base sub.lift)).check family.codes.projection = true
    · simp only [Option.bind_some, readFields, dite_eq_left ready, Process.result, graph_exact]
    · simp only [Option.bind_some, readFields, dite_eq_right ready, Process.result]

def normalizeOperands (source : Source Γ family d) : Source Γ family d :=
  ⟨source.base, source.fields.normalizeOperands⟩

theorem execute_normalize (source : Source Γ family d) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.normalizeOperands.execute env sub).run = (source.execute env sub).run := by
  rw [execute_lexical, execute_lexical]
  exact (relatedFields (family.context.rename source.base sub.lift) (source.fields.lexical_normalize env sub)).symm

theorem execute_pull (source : Source Γ family d) (env : Environment Γ d)
    (sub : CubeSub d e) (probe : CubeSub e f) {filler : family.At (e+1)}
    (seen : (source.execute env sub).run = some filler) :
    (source.execute env (sub.thenDo probe)).run = some (family.restrict filler probe.lift) := by
  rw [source.execute_lexical] at seen ⊢
  obtain ⟨fields, read, found⟩ := Option.bind_eq_some_iff.mp seen
  let base := family.context.rename source.base sub.lift
  unfold readFields at found
  by_cases ready : (box fields base).check family.codes.projection = true
  · rw [dite_eq_left ready] at found
    let valid := ((box fields base).check_iff family.codes.projection).mp ready
    let original := certify fields base valid
    obtain ⟨fresh, accepted, cover⟩ := source.fields.lexical_pull_cover env sub probe read valid
    let pulled := checkedRaw ((box fields base).reindex probe) (valid.reindex probe)
    have freshValid := cover.valid pulled
    let baseAgain := family.context.rename source.base (sub.thenDo probe).lift
    let restrictedBase := family.context.rename base probe.lift
    have sameBase : family.context.denote restrictedBase = family.context.denote baseAgain := by
      unfold restrictedBase baseAgain base
      rw [family.context.rename_denote, family.context.rename_denote, family.context.rename_denote,
        family.context.family.compose, CubeSub.lift_compose]
    have newValid : RawBox.Valid family.codes.projection (box fresh baseAgain) :=
      { capAt := freshValid.capAt.trans (congrArg (fun x => family.context.family.restrict x (CubeSub.close false)) sameBase)
        lower := freshValid.lower
        overLine := by
          intro row listed g map active
          exact (freshValid.overLine row listed map active).trans
            (congrArg (fun x => family.context.family.restrict x map.lift) sameBase)
        agrees := freshValid.agrees }
    let current := certify fresh baseAgain newValid
    have boxEq : original.box.pull probe = current.box := by
      have maps := original.reindex_box probe pulled
      have aligned : RawBox.CoverReplacement (box fresh restrictedBase) (box fresh baseAgain) :=
        ⟨sameBase, rfl, fun _ => Iff.rfl, fun {_} a row atRow next inNext here there => by
          let already := certify fresh restrictedBase freshValid
          have side := (already.extent_exact a).mpr ⟨row, atRow, here⟩
          exact (already.row_exact a side row atRow here).symm.trans (already.row_exact a side next inNext there)⟩
      exact maps.symm.trans ((cover.box_eq pulled (certify fresh restrictedBase freshValid)).trans
        (aligned.box_eq (certify fresh restrictedBase freshValid) current))
    have exactFiller := (family.type.kan.cchmFilling.natural original.box original.allowed probe).trans
      (family.type.kan.cchmFilling.fill_equal boxEq _ current.allowed)
    rw [accepted, Option.bind_some, readFields, dite_eq_left (((box fresh baseAgain).check_iff _).mpr newValid)]
    apply congrArg some
    exact exactFiller.symm.trans (congrArg (fun value => family.restrict value probe.lift) (Option.some.inj found))
  · exact False.elim (by rw [dite_eq_right ready] at found; contradiction)

end Source

namespace MovingNumeral

open AnnotatedJudgementCheck (intervalLanguage)
open ComposedKanInference.NestedSystems (Expr)

private abbrev naturals := ComposedKanInference.NativeNat.family intervalLanguage

private def source : Source [naturals] naturals 1 :=
  ⟨.literal 1 true, ⟨.cut (.var .here) (.var .here),
    .cons (.literal 0 true) (.var .here) .nil⟩⟩

private def values : Environment [naturals] 1 :=
  Environment.extend (Γ := []) (fun {_} name => nomatch name)
    (.ordinary (.given (.literal 0 true, 3)) : Expr naturals 1)

private def reversed : CubeSub 1 1 := fun i => .literal i false

#guard ((source.execute values CubeSub.identity).run.map (fun value => value.2)) == some 3
#guard ((source.execute values reversed).run.map (fun value => value.2)) == some 3
#guard ((source.normalizeOperands.execute values reversed).run.map (fun value => value.2)) == some 3

theorem recheck_actual {member : naturals.At 2}
    (seen : (source.execute values CubeSub.identity).run = some member) :
    (source.execute values reversed).run = some (naturals.restrict member reversed.lift) := by
  have after := source.execute_pull values CubeSub.identity reversed seen
  rwa [cube_left_identity] at after

end MovingNumeral

end NatCubical.Glue.Sections.OpenNativeFilling
