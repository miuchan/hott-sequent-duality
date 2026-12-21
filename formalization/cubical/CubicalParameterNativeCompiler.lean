import CubicalParameterNativeHeads
import CubicalParameterDecoratedQuote

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NativeJudgement (RuleTree)
open NativeReading (Conversion)

structure CertifiedParameterNative {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (source : ParameterRaw scope) where
  typed : Typed scope
  checked : ParameterElaborates registry source typed
  native : NativeReading typed
  shape : native.proof.tree = source.ruleTree

private theorem sameCompositionResult {context : Presheaf.{0}} {scope : Telescope context count}
    {written : CodedComposition scope arity} (cap : TypedAt scope written.capType)
    {first second : (i : Fin arity) → TypedAt (written.sideScope i) (written.sideType i)} (same : first = second)
    (firstFit : written.boundary.test cap.member (fun i => (first i).member) = true)
    (secondFit : written.boundary.test cap.member (fun i => (second i).member) = true) :
    written.result cap first firstFit = written.result cap second secondFit := by
  subst second
  rfl

namespace ParameterRaw

/-- One pass runs the same local queries as ordinary elaboration and
retains their proof-relevant data. The certificate is returned in
`Type`, including the complete native rule tree. -/
def certifyNative (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    (source : ParameterRaw scope) → Option (CertifiedParameterNative registry source)
  | _, _, _, .given form member => some ⟨.given form member, .given form member, ⟨.supplied form member, rfl⟩, rfl⟩
  | _, _, _, .variable scope index =>
    some ⟨.reference scope index, .variable scope index, ⟨.variable scope index, rfl⟩, rfl⟩
  | _, _, _, .lambda head body => do
    let found ← certifyNative registry body
    return ⟨.lambda head found.typed, .lambda head found.checked,
      ⟨.lambda head found.native.proof, congrArg (Derivation.pi head) found.native.formation⟩,
      congrArg (fun prior => RuleTree.node .lambda [prior]) found.shape⟩
  | _, _, _, .apply head tail fn arg => do
    let f ← certifyNative registry fn
    let a ← certifyNative registry arg
    let function : Conversion (input := f.typed) registry _ ← Conversion.select f.typed registry (.pi head tail)
    let argument : Conversion (input := a.typed) registry _ ← Conversion.select a.typed registry head
    return ⟨.apply tail function.typed argument.typed,
      .apply head tail f.checked a.checked function.checked argument.checked,
      ⟨.apply tail (function.native f.native).proof (argument.native a.native).proof, rfl⟩,
      by simp only [NativeJudgement.tree, ParameterRaw.ruleTree, Conversion.native_tree, f.shape, a.shape]⟩
  | _, _, _, .pair head tail left right => do
    let a ← certifyNative registry left
    let b ← certifyNative registry right
    let first : Conversion (input := a.typed) registry _ ← Conversion.select a.typed registry head
    let second : Conversion (input := b.typed) registry _ ← Conversion.select b.typed registry (.pull tail first.typed.member.member)
    return ⟨.pair tail first.typed second.typed,
      .pair head tail a.checked b.checked first.checked second.checked,
      ⟨.pair tail (first.native a.native).proof (second.native b.native).proof, rfl⟩,
      by simp only [NativeJudgement.tree, ParameterRaw.ruleTree, Conversion.native_tree, a.shape, b.shape]⟩
  | _, _, _, .first head tail input => do
    let found ← certifyNative registry input
    let operand : Conversion (input := found.typed) registry _ ← Conversion.select found.typed registry (.sigma head tail)
    return ⟨.first head operand.typed, .first head tail found.checked operand.checked,
      ⟨.first head (operand.native found.native).proof, rfl⟩,
      congrArg (fun prior => RuleTree.node .first [prior]) found.shape⟩
  | _, _, _, .second head tail input => do
    let found ← certifyNative registry input
    let operand : Conversion (input := found.typed) registry _ ← Conversion.select found.typed registry (.sigma head tail)
    return ⟨.second tail operand.typed, .second head tail found.checked operand.checked,
      ⟨.second tail (operand.native found.native).proof, rfl⟩,
      congrArg (fun prior => RuleTree.node .second [prior]) found.shape⟩
  | _, _, _, .substitute newScope written raw => do
    let found ← certifyNative registry raw
    return ⟨.substitute newScope written found.typed, .substitute newScope written found.checked,
      ⟨.substitute rfl written found.native.proof,
        congrArg (fun form => Derivation.pull form _) found.native.formation⟩, found.shape⟩
  | _, _, _, .ascribe form raw => do
    let found ← certifyNative registry raw
    let operand : Conversion (input := found.typed) registry _ ← Conversion.select found.typed registry form
    return ⟨⟨_, operand.typed⟩, .ascribe form found.checked operand.checked, operand.native found.native, found.shape⟩
  | _, _, _, .pathAbstract raw => do
    let found ← certifyNative registry raw
    return ⟨.pathAbstract found.typed, .pathAbstract found.checked,
      ⟨.path found.native.proof, congrArg (fun form => DependentPaths.formPath form _) found.native.formation⟩,
      congrArg (fun prior => RuleTree.node .path [prior]) found.shape⟩
  | _, _, _, .pathAbstractAt written lower upper body => do
    let lowerRead ← certifyNative registry lower
    let upperRead ← certifyNative registry upper
    let bodyRead ← certifyNative registry body
    let low : Conversion (input := lowerRead.typed) registry _ ← Conversion.select lowerRead.typed registry (written.endpointFormation false)
    let high : Conversion (input := upperRead.typed) registry _ ← Conversion.select upperRead.typed registry (written.endpointFormation true)
    let term : Conversion (input := bodyRead.typed) registry _ ← Conversion.select bodyRead.typed registry written.formation
    let ends := written.endpoints low.typed.member high.typed.member
    if boundary : written.boundary.test term.typed.member ends = true then
      let lowProof := (low.native lowerRead.native).proof
      let highProof := (high.native upperRead.native).proof
      let bodyProof := (term.native bodyRead.native).proof
      let proof := NativeJudgement.pathAt (ends := ends)
        (fun side => match side with | false => lowProof | true => highProof)
        bodyProof ((written.boundary.exact _ _).mp boundary)
      return ⟨.pathAbstractAt written low.typed high.typed term.typed boundary,
        .pathAbstractAt written lowerRead.checked upperRead.checked bodyRead.checked
          low.checked high.checked term.checked boundary,
        ⟨proof, rfl⟩, by
          change RuleTree.node .pathAt [lowProof.tree, highProof.tree, bodyProof.tree] =
            RuleTree.node .pathAt [lower.ruleTree, upper.ruleTree, body.ruleTree]
          rw [low.native_tree lowerRead.native, high.native_tree upperRead.native, term.native_tree bodyRead.native,
            lowerRead.shape, upperRead.shape, bodyRead.shape]⟩
    else none
  | _, _, _, .pathApply raw position => do
    let found ← certifyNative registry raw
    let head ← found.native.selectPathApply position
    return ⟨head.typed, .pathApply position found.checked head.checked, head.native,
      head.shape.trans (congrArg (fun prior => RuleTree.node .pathApply [prior]) found.shape)⟩
  | _, _, _, .glue formed agreement base part => do
    let baseRead ← certifyNative registry base
    let partRead ← certifyNative registry part
    let whole : Conversion (input := baseRead.typed) registry _ ← Conversion.select baseRead.typed registry formed.base
    let narrow : Conversion (input := partRead.typed) registry _ ← Conversion.select partRead.typed registry formed.part
    if agrees : agreement.test whole.typed.member narrow.typed.member = true then
      let compatible := (agreement.exact _ _).mp agrees
      return ⟨.glueValue formed whole.typed narrow.typed compatible,
        .glue formed agreement baseRead.checked partRead.checked whole.checked narrow.checked agrees,
        ⟨.glue formed (whole.native baseRead.native).proof (narrow.native partRead.native).proof compatible, rfl⟩,
        by simp only [NativeJudgement.tree, ParameterRaw.ruleTree, Conversion.native_tree, baseRead.shape, partRead.shape]⟩
    else none
  | _, _, _, .unglue raw => do
    let found ← certifyNative registry raw
    let head ← found.native.selectUnglue
    return ⟨head.typed, .unglue found.checked head.checked, head.native,
      head.shape.trans (congrArg (fun prior => RuleTree.node .unglue [prior]) found.shape)⟩
  | _, _, _, .ascribeRussell formed meaning code raw => do
    let codeRead ← certifyNative registry code
    let valueRead ← certifyNative registry raw
    let selectedCode : Conversion (input := codeRead.typed) registry _ ← Conversion.select codeRead.typed registry formed
    let selectedValue : Conversion (input := valueRead.typed) registry _ ← Conversion.select valueRead.typed registry
      (DependentRussell.selectedFormation selectedCode.typed.member meaning)
    return ⟨⟨_, selectedValue.typed⟩, .ascribeRussell formed meaning codeRead.checked valueRead.checked
        selectedCode.checked (congrArg (Option.map fun typed => (⟨_, typed⟩ : Typed _)) selectedValue.checked),
      ⟨.russell meaning (selectedCode.native codeRead.native).proof (selectedValue.native valueRead.native).proof, rfl⟩,
      by simp only [NativeJudgement.tree, ParameterRaw.ruleTree, Conversion.native_tree, codeRead.shape, valueRead.shape]⟩
  | _, _, _, .compose written cap walls => do
    let initial ← certifyNative registry cap
    let sideReads ← allTable (fun i => certifyNative registry (walls i))
    let lower : Conversion (input := initial.typed) registry _ ← Conversion.select initial.typed registry written.capFormation
    let sides : (i : Fin _) → Conversion (input := (sideReads i).typed) registry (written.sideFormation i) ←
      allTable (fun i => Conversion.select (sideReads i).typed registry (written.sideFormation i))
    if boundary : written.boundary.test lower.typed.member (fun i => (sides i).typed.member) = true then
      let fit := (written.boundary.exact _ _).mp boundary
      return ⟨written.result lower.typed (fun i => (sides i).typed) boundary,
        .compose written initial.checked (fun i => (sideReads i).checked)
          lower.checked (fun i => (sides i).checked) boundary,
        ⟨.kan written.faces written.formed (lower.native initial.native).proof
          (fun i => ((sides i).native (sideReads i).native).proof) fit, rfl⟩, by
          simp only [NativeJudgement.tree, ParameterRaw.ruleTree, Conversion.native_tree, initial.shape]
          exact congrArg (fun table => RuleTree.node .kan (cap.ruleTree :: List.ofFn table))
            (funext fun i => (sideReads i).shape)⟩
    else none

theorem certifyNative_sound {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source : ParameterRaw scope} (result : CertifiedParameterNative registry source) :
    source.infer registry = some result.typed :=
  (infer_iff registry source result.typed).2 result.checked

/-- Completeness is checked against the original elaboration relation,
including the dependent second component and the same wall indices. -/
theorem certifyNative_complete {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {source : ParameterRaw scope} {typed : Typed scope}
    (checked : ParameterElaborates registry source typed) :
    ∃ result, source.certifyNative registry = some result ∧ result.typed = typed := by
  induction checked with
  | given form member => simp [certifyNative]
  | «variable» scope index => simp [certifyNative]
  | lambda head _ bodyIH =>
    obtain ⟨body, available, rfl⟩ := bodyIH
    simp only [certifyNative, available, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl, rfl⟩
  | apply head tail _ _ fnFits argFits fnIH argIH =>
    obtain ⟨fn, fnRead, rfl⟩ := fnIH
    obtain ⟨arg, argRead, rfl⟩ := argIH
    obtain ⟨actualFn, selectedFn, rfl⟩ := Conversion.select_complete _ _ fnFits
    obtain ⟨actualArg, selectedArg, rfl⟩ := Conversion.select_complete _ _ argFits
    simp only [certifyNative, fnRead, argRead, selectedFn, selectedArg, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl, rfl⟩
  | pair head tail _ _ leftFits rightFits leftIH rightIH =>
    obtain ⟨left, leftRead, rfl⟩ := leftIH
    obtain ⟨right, rightRead, rfl⟩ := rightIH
    obtain ⟨first, selectedFirst, rfl⟩ := Conversion.select_complete _ _ leftFits
    obtain ⟨second, selectedSecond, rfl⟩ := Conversion.select_complete _ _ rightFits
    simp only [certifyNative, leftRead, rightRead, selectedFirst, selectedSecond, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl, rfl⟩
  | first head tail _ fits ih | second head tail _ fits ih =>
    obtain ⟨operand, read, rfl⟩ := ih
    obtain ⟨selected, result, rfl⟩ := Conversion.select_complete _ _ fits
    simp only [certifyNative, read, result, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl, rfl⟩
  | substitute scope written _ ih =>
    obtain ⟨body, read, rfl⟩ := ih
    simp only [certifyNative, read, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl, rfl⟩
  | ascribe form _ fits ih =>
    obtain ⟨operand, read, rfl⟩ := ih
    obtain ⟨selected, result, rfl⟩ := Conversion.select_complete _ _ fits
    simp only [certifyNative, read, result, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl, rfl⟩
  | pathAbstract _ ih =>
    obtain ⟨body, read, rfl⟩ := ih
    simp only [certifyNative, read, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl, rfl⟩
  | pathAbstractAt written _ _ _ lowerFits upperFits bodyFits boundary lowerIH upperIH bodyIH =>
    obtain ⟨lower, lowRead, rfl⟩ := lowerIH
    obtain ⟨upper, highRead, rfl⟩ := upperIH
    obtain ⟨body, bodyRead, rfl⟩ := bodyIH
    obtain ⟨low, selectLow, rfl⟩ := Conversion.select_complete _ _ lowerFits
    obtain ⟨high, selectHigh, rfl⟩ := Conversion.select_complete _ _ upperFits
    obtain ⟨actualBody, selectBody, rfl⟩ := Conversion.select_complete _ _ bodyFits
    simp only [certifyNative, lowRead, highRead, bodyRead, selectLow, selectHigh, selectBody,
      Option.bind_eq_bind, Option.bind_some, dite_eq_left boundary]
    exact ⟨_, rfl, rfl⟩
  | pathApply position _ selected ih =>
    obtain ⟨operand, read, rfl⟩ := ih
    obtain ⟨head, found, rfl⟩ := Option.map_eq_some_iff.mp
      ((operand.native.selectPathApply_read position).trans selected)
    simp only [certifyNative, read, found, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl, rfl⟩
  | glue formed agreement _ _ baseFits partFits agrees baseIH partIH =>
    obtain ⟨base, baseRead, rfl⟩ := baseIH
    obtain ⟨part, partRead, rfl⟩ := partIH
    obtain ⟨whole, selectWhole, rfl⟩ := Conversion.select_complete _ _ baseFits
    obtain ⟨narrow, selectNarrow, rfl⟩ := Conversion.select_complete _ _ partFits
    simp only [certifyNative, baseRead, partRead, selectWhole, selectNarrow, Option.bind_eq_bind,
      Option.bind_some, dite_eq_left agrees]
    exact ⟨_, rfl, rfl⟩
  | unglue _ selected ih =>
    obtain ⟨operand, read, rfl⟩ := ih
    obtain ⟨head, found, rfl⟩ := Option.map_eq_some_iff.mp (operand.native.selectUnglue_read.trans selected)
    simp only [certifyNative, read, found, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl, rfl⟩
  | ascribeRussell formed meaning _ _ codeFits selected codeIH valueIH =>
    obtain ⟨code, codeRead, rfl⟩ := codeIH
    obtain ⟨value, valueRead, rfl⟩ := valueIH
    obtain ⟨codeActual, selectCode, rfl⟩ := Conversion.select_complete _ _ codeFits
    unfold Typed.ascribeDecoded at selected
    obtain ⟨valueChecked, valueFits, rfl⟩ := Option.map_eq_some_iff.mp selected
    obtain ⟨valueActual, selectValue, rfl⟩ := Conversion.select_complete _ _ valueFits
    simp only [certifyNative, codeRead, valueRead, selectCode, selectValue, Option.bind_eq_bind, Option.bind_some]
    exact ⟨_, rfl, rfl⟩
  | compose written _ _ capFits wallFits boundary capIH wallIH =>
    rename_i capTerm walls capBefore capAfter wallsBefore wallsAfter capProof wallProofs
    obtain ⟨cap, capRead, rfl⟩ := capIH
    obtain ⟨lower, selectLower, rfl⟩ := Conversion.select_complete _ _ capFits
    let readings := fun i => Classical.choose (wallIH i)
    have wallRead : ∀ i, certifyNative registry (walls i) = some (readings i) :=
      fun i => (Classical.choose_spec (wallIH i)).1
    have wallTyped : ∀ i, (readings i).typed = wallsBefore i :=
      fun i => (Classical.choose_spec (wallIH i)).2
    have wallSelect : ∀ i, ∃ selection,
        Conversion.select (readings i).typed registry (written.sideFormation i) = some selection ∧
          selection.typed = wallsAfter i := by
      intro i
      have fits : (readings i).typed.coerceTo registry (written.sideFormation i) = some (wallsAfter i) := by
        rw [wallTyped i]
        exact wallFits i
      exact Conversion.select_complete _ _ fits
    let selections := fun i => Classical.choose (wallSelect i)
    have selectedWalls : allTable (fun i => Conversion.select (readings i).typed registry
        (written.sideFormation i)) = some selections :=
      allTable_complete _ _ (fun i => (Classical.choose_spec (wallSelect i)).1)
    have exactWalls : (fun i => (selections i).typed) = wallsAfter :=
      funext (fun i => (Classical.choose_spec (wallSelect i)).2)
    have fits : written.boundary.test lower.typed.member (fun i => (selections i).typed.member) = true := by
      rw [show (fun i => (selections i).typed.member) = (fun i => (wallsAfter i).member)
        from congrArg (fun table i => (table i).member) exactWalls]
      exact boundary
    simp only [certifyNative, capRead, allTable_complete _ _ wallRead, selectLower, selectedWalls,
      Option.bind_eq_bind, Option.bind_some, dite_eq_left fits]
    refine ⟨_, rfl, ?_⟩
    exact sameCompositionResult lower.typed exactWalls fits boundary

/-- Successful outputs and failures coincide with the original
checker, while the new successful output also carries the native tree. -/
theorem certifyNative_infer {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (source : ParameterRaw scope) :
    (source.certifyNative registry).map CertifiedParameterNative.typed = source.infer registry := by
  cases run : source.certifyNative registry with
  | some result => exact (certifyNative_sound result).symm
  | none =>
    cases ordinary : source.infer registry with
    | none => rfl
    | some expected =>
      obtain ⟨result, found, _⟩ := certifyNative_complete (infer_sound ordinary)
      rw [run] at found
      contradiction

/-- The ordinary input checker, native cut elimination, and decorated
readback compose to an executable transformation on original syntax. -/
def eliminateToDecorated {context : Presheaf.{0}} {scope : Telescope context count}
    (source : ParameterRaw scope) (registry : Conversions) : Option (ParameterSurface scope) :=
  (source.certifyNative registry).map fun input => .decorated input.native.proof.eliminateDecorated

def eliminateToDecoratedAlong {context new : Presheaf.{0}} {scope : Telescope context count}
    (source : ParameterRaw scope) (registry : Conversions) (target : Telescope new newCount)
    (change : Map new context) : Option (ParameterSurface target) :=
  (source.certifyNative registry).map fun input => .decorated (input.native.proof.eliminateDecoratedAlong target change)

theorem eliminateToDecorated_exact {context : Presheaf.{0}} {scope : Telescope context count}
    (source : ParameterRaw scope) (registry receiver : Conversions) :
    (source.eliminateToDecorated registry).bind (ParameterSurface.infer receiver) =
      (source.infer registry).map Typed.inferredMember := by
  rw [← source.certifyNative_infer registry]
  unfold eliminateToDecorated
  cases source.certifyNative registry with
  | none => rfl
  | some input =>
    simp only [Option.map_some, Option.bind_some, ParameterSurface.infer, ParameterDecorated.inferredMember,
      NativeJudgement.eliminateDecorated_read, NativeJudgement.eliminate_formation, input.native.formation]
    rfl

theorem eliminateToDecoratedAlong_exact {context new : Presheaf.{0}} {scope : Telescope context count}
    (source : ParameterRaw scope) (registry receiver : Conversions) (target : Telescope new newCount)
    (change : Map new context) :
    (source.eliminateToDecoratedAlong registry target change).bind (ParameterSurface.infer receiver) =
      (source.infer registry).map (fun typed =>
        ⟨typed.type.reindex change, typed.checked.member.pull change, .pull typed.checked.derivation.formation change⟩) := by
  rw [← source.certifyNative_infer registry]
  unfold eliminateToDecoratedAlong
  cases source.certifyNative registry with
  | none => rfl
  | some input =>
    simp only [Option.map_some, Option.bind_some, ParameterSurface.infer, ParameterDecorated.inferredMember,
      NativeJudgement.eliminateDecoratedAlong_read, NativeJudgement.eliminateAlong_formation, input.native.formation]

theorem eliminateToDecorated_shape {context : Presheaf.{0}} {scope : Telescope context count}
    {source : ParameterRaw scope} {registry : Conversions} {result : ParameterSurface scope}
    (produced : source.eliminateToDecorated registry = some result) :
    result.CutFreeSyntax ∧ result.ruleTree = source.ruleTree := by
  obtain ⟨input, _, rfl⟩ := Option.map_eq_some_iff.mp produced
  exact ⟨True.intro, ((input.native.proof.eliminate.quoteDecorated_tree).trans
    input.native.proof.eliminate_tree).trans input.shape⟩

theorem eliminateToDecoratedAlong_shape {context new : Presheaf.{0}} {scope : Telescope context count}
    {source : ParameterRaw scope} {registry : Conversions} {target : Telescope new newCount} {change : Map new context}
    {result : ParameterSurface target} (produced : source.eliminateToDecoratedAlong registry target change = some result) :
    result.CutFreeSyntax ∧ result.ruleTree = source.ruleTree := by
  obtain ⟨input, _, rfl⟩ := Option.map_eq_some_iff.mp produced
  exact ⟨True.intro, (((input.native.proof.eliminateAlong target change).quoteDecorated_tree).trans
    (input.native.proof.eliminateAlong_tree target change)).trans input.shape⟩

end ParameterRaw

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
