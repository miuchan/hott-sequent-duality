import CubicalSignatureKaposiKovacsDisplayedInfinitaryApply
import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive
import CubicalSignatureKaposiKovacsDisplayedRecursiveJExample

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedInfinitaryApplyExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedRecursiveJ.Example (initial start)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase fieldPrefix field_commutes)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness Locals ScopeWeakening decodedField)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes Step Compiled compileField noOtherCodes noCodeIdentities)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedCompilationTrace (State History Trace FieldSuffix)
open SignatureKaposiKovacsDisplayedExternal (arguments retain sourceArgument smallProduct)
open SignatureKaposiKovacsDisplayedInfinitaryCodes
  (ProductSource compile sourceCode cutCode functionDisplayMatches applyCanonical
    applicationCode selectedFunction canonicalApplication_code
    readCanonicalInfinitaryApplyFrom_replays)
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader readCode readMember readCode_variable readMember_variable readMember_infinitaryApply
    readHistoricalProductBody readHistoricalProductBody_variable)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedOlderPositive (Point)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (openedScope openedErase)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (opening motiveParameter opening_square)
open SignatureKaposiKovacsDisplayedVaryingJ (binder)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback)
open SignatureExternalProducts (Argument ProductHead)
open SignatureLexicalTypeClosure (TypeForm)

set_option maxHeartbeats 1000000
set_option maxRecDepth 1800

noncomputable section

private def natFamily (X : Context.{0}) : Fibrant.{1,0} X :=
  PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def numeral (X : Context.{0}) (n : Nat) : Argument (natFamily X) :=
  ⟨Term.named ⟨fun point => ⟨point, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

variable (heads : ∀ X : Context.{0}, (code : Map X russellUniverse.{0}) → Option (ProductHead code))

private def host : Host.{0} where
  external := {
    type := fun X token => if token = 7 then some (natFamily X) else none
    term := fun X token => some ⟨natFamily X, numeral X token⟩ }
  identity := SignatureKaposiKovacsDisplayedRecursiveJ.Example.host.identity
  smallProduct := heads

private abbrev locals : Locals (host heads) start := Locals.empty

private def sort : Step (host := host heads) .universeType start :=
  ⟨universeDisplay initial start, (locals heads).bindUniverse⟩

private theorem sort_accepted :
    compileField noOtherCodes noCodeIdentities (locals heads) (Recipe.ofDerives (.typeUniverse initial)) =
      some (sort heads) :=
  (Recipe.universeType (host := host heads) initial).ofDerives_replay (.typeUniverse initial) ▸ rfl

private abbrev original := initial.bind .universeType
private abbrev originalErase := fieldErase (universeDisplay initial start)
private abbrev external := natFamily original.base
private abbrev extOriginal := original.underExternal external
private abbrev extErase := (retain original external originalErase).value
private abbrev argumentsAtOriginal := arguments original external originalErase

private theorem external_square : argumentsAtOriginal.family.projection.thenMap originalErase =
    extErase.thenMap (ScopeWeakening.external original external).map :=
  (Map.equal_of_apply_eq (retain original external originalErase).over).symm

private def originalCode : CheckedCode (host heads) originalErase (.variable 0) := CheckedCode.ofUniverse start

private def productBody : CheckedCode (host heads) (scope := extOriginal) extErase (.variable 0) :=
  (originalCode heads).weaken (ScopeWeakening.external original external) argumentsAtOriginal.family.projection external_square

private theorem external_checked : (host heads).external.type original.base 7 = some external := rfl

private def productSource : RawTerm := .infinitaryProduct 7 (.variable 0)
def functionSource : RawType := .decode productSource

private def originalProduct : CheckedCode (host heads) originalErase productSource :=
  compile originalErase (external_checked heads) (productBody heads)

private def productReader : OtherCodes (host heads) := Trace.atScope originalErase fun
  | .infinitaryProduct 7 (.variable 0) => some (originalProduct heads)
  | _ => none

private theorem product_reader :
    productReader heads (sort heads).locals productSource = some (originalProduct heads) :=
  Trace.atScope_here _ _ _

private abbrev functionType := TypeForm.decoded (originalProduct heads).code
private def functionFamily := decodedField originalErase (originalProduct heads).code (originalProduct heads).witness

private def functionStep : Step (host := host heads) (functionType heads) originalErase :=
  ⟨functionFamily heads, (sort heads).locals.bind (functionFamily heads) none⟩

private theorem functionAccepted :
    compileField (productReader heads) noCodeIdentities (sort heads).locals
      (Recipe.ofDerives (.decode (originalProduct heads).checked)) = some (functionStep heads) := by
  have exactRecipe : Recipe.ofDerives (.decode (originalProduct heads).checked) =
      Recipe.decoded (originalProduct heads).checked :=
    eq_of_heq ((Recipe.ofDerives (.decode (originalProduct heads).checked)).source_unique
      (Recipe.decoded (originalProduct heads).checked))
  rw [exactRecipe]
  unfold compileField
  change ((SignatureKaposiKovacsDisplayedLocalCompiler.decoded (productReader heads) (sort heads).locals
    (originalProduct heads).checked (fieldValue (functionType heads) originalErase))).map _ = _
  unfold SignatureKaposiKovacsDisplayedLocalCompiler.decoded SignatureKaposiKovacsDisplayedLocalCompiler.evaluatedCode
  have selected : SignatureKaposiKovacsDisplayedLocalCompiler.selectCode (productReader heads) (sort heads).locals productSource =
      some (originalProduct heads) :=
    product_reader heads
  rw [selected]
  rfl

private abbrev previous := original.bind (functionType heads)
private abbrev previousErase := fieldErase (functionFamily heads)
private def suffixStep : Step (host := host heads) (.universeType (Γ := (previous heads).total)) (previousErase heads) :=
  ⟨universeDisplay (previous heads) (previousErase heads), (functionStep heads).locals.bindUniverse⟩

private theorem suffixAccepted :
    compileField noOtherCodes noCodeIdentities (functionStep heads).locals
      (Recipe.ofDerives (.typeUniverse (previous heads))) = some (suffixStep heads) :=
  (Recipe.universeType (host := host heads) (previous heads)).ofDerives_replay (.typeUniverse (previous heads)) ▸ rfl

/-- The actual accepted prefix consists of a universe, a code-defined
    infinitary function, and a further universe introduced afterward. -/
def state : State (locals heads) := by
  let written := [.typeUniverse, functionSource, .typeUniverse]
  let fields : Fields (host heads) initial written :=
    .extend .universeType (.typeUniverse _)
      (.extend (functionType heads) (.decode (originalProduct heads).checked)
        (.extend .universeType (.typeUniverse _) (.empty _)))
  let compiled : Compiled fields start :=
    ⟨.extend (sort heads).family (.extend (functionFamily heads) (.extend (suffixStep heads).family (.empty _))),
      (suffixStep heads).locals⟩
  let accepted : History (locals heads) compiled :=
    .extend noOtherCodes noCodeIdentities (sort heads) (sort_accepted heads)
      (.extend (productReader heads) noCodeIdentities (functionStep heads) (functionAccepted heads)
        (.extend noOtherCodes noCodeIdentities (suffixStep heads) (suffixAccepted heads)
          (.empty (suffixStep heads).locals) none) none) none
  exact ⟨written, fields, compiled, accepted⟩

private abbrev current := (previous heads).bind .universeType
private abbrev erase := fieldErase (suffixStep heads).family
private def anchor : CheckedCode (host heads) (scope := current heads) (erase heads) (.variable 0) :=
  CheckedCode.ofUniverse (previousErase heads)

private def tail : Fields (host heads) (previous heads) [.typeUniverse] :=
  .extend .universeType (.typeUniverse _) (.empty _)

private def tailDisplay : DisplayedFields (tail heads) (previousErase heads) :=
  .extend (suffixStep heads).family (.empty _)

private def reference : FieldSuffix (productReader heads) noCodeIdentities (current heads) _ (erase heads) :=
  ⟨⟨original, _, originalErase, (sort heads).locals, functionSource, functionType heads,
    .decode (originalProduct heads).checked, functionStep heads, functionAccepted heads⟩,
    [.typeUniverse], tail heads, tailDisplay heads, rfl, rfl, HEq.rfl⟩

/-- The earlier written declaration and actual suffix choose the function
    at index 3 and put the original body at index 4 in the motive. -/
theorem inherited_product_source :
    ProductSource.ofFieldSuffix (reference heads) 2 = some ⟨7, .variable 4⟩ :=
  ProductSource.ofFieldSuffix_replays (reference heads) 2 (token := 7) (body := .variable 0) rfl

private def selectedPoint : Point (host := host heads) (erase heads) 1 :=
  Point.fromSuffix originalErase (originalProduct heads).code (originalProduct heads).witness
    (tail heads) (tailDisplay heads)

private theorem selected_point :
    (reference heads).decodedPoint (token := productSource) rfl = some (selectedPoint heads) := by
  apply FieldSuffix.decodedPoint_known (originalProduct heads) (sort heads).locals (tail heads) (tailDisplay heads)
    (functionAccepted heads)
  unfold SignatureKaposiKovacsDisplayedLocalCompiler.evaluatedCode
  have exactRead : SignatureKaposiKovacsDisplayedLocalCompiler.selectCode (productReader heads) (sort heads).locals productSource =
      some (originalProduct heads) := product_reader heads
  erw [exactRead]
  rfl

private def originalFunction : Reading (host heads) (erase heads) (.variable 1) :=
  Reading.ofPoint (selectedPoint heads)

private theorem selected_function :
    (state heads).accepted.members (.variable 1) = some (originalFunction heads) := by
  have present : 1 < (state heads).written.length := by
    change 1 < 3
    decide
  have found : (state heads).accepted.points 1 = some (selectedPoint heads) :=
    (state heads).accepted.points_of_decodedPoint 1 present (source := productSource) rfl
      (reference := reference heads) rfl rfl rfl (selected_point heads)
  change ((state heads).accepted.points 1).map Reading.ofPoint = _
  rw [found]
  rfl

private abbrev currentReader : Reader (host heads) (scope := current heads) (erase heads) :=
  (state heads).accepted.scopedReader
private abbrev after : Reader (host heads) (scope := openedScope (anchor heads)) (openedErase (anchor heads)) :=
  (currentReader heads).openCode (anchor heads)
private abbrev openMap := motiveParameter (anchor heads)
private abbrev binderWeakening := ScopeWeakening.motive (current heads) (binder (anchor heads))

private def openedFunction : Reading (host heads) (openedErase (anchor heads)) (.variable 3) :=
  (originalFunction heads).weakenVariable (binderWeakening heads) (openMap heads) (opening_square (anchor heads))

private theorem opened_member :
    (after heads).members (.variable 3) = some (openedFunction heads) :=
  (opening (anchor heads)).inherited_variable (state heads).accepted.members (selected_function heads)

private theorem base_code_misses :
    (currentReader heads).environment.codes (.variable 1) = none := by
  change ((((state heads).accepted.members (.variable 1)).map Readback.member).orElse
    fun _ => ((state heads).accepted.roots 1).map Readback.stage).bind Readback.asCode = _
  rw [selected_function heads]
  rfl

private theorem opened_code_misses : (after heads).codes (.variable 3) = none := by
  let prior := (currentReader heads).environment
  let stage := (opening (anchor heads)).codes prior
  have absent : prior.locals 1 = none := rfl
  have lookup := prior.locals.weaken_lookup (binderWeakening heads) (openMap heads) (opening_square (anchor heads)) 1
  rw [absent] at lookup
  have localRead : stage.locals 3 = none := lookup
  change ((stage.locals 3).orElse (fun _ => stage.codes (.variable 3))) = _
  rw [localRead, Option.orElse_none]
  change ((prior.codes (.variable 1)).bind fun earlier =>
    SignatureKaposiKovacsDisplayedCodeWeakening.recheck _ _ _ earlier (.variable 3)) = _
  erw [base_code_misses heads]
  rfl

/-- The actual decoded function is read after the suffix field and two
    binders, using the same displayed witness as its declaration. -/
theorem opened_function_reads (depth : Nat) :
    readMember depth (after heads) (.variable 3) = some (openedFunction heads) :=
  readMember_variable (after heads) depth 3 (opened_code_misses heads) (opened_member heads)

private def codeAfterFunction : CheckedCode (host heads) (previousErase heads) (.variable 1) :=
  (originalCode heads).weaken (ScopeWeakening.bind original (functionType heads))
    (fieldPrefix (functionFamily heads)) (field_commutes (functionFamily heads))

private def codeBeforeMotive : CheckedCode (host heads) (erase heads) (.variable 2) :=
  (codeAfterFunction heads).weaken (ScopeWeakening.bind (previous heads) .universeType)
    (fieldPrefix (suffixStep heads).family) (field_commutes (suffixStep heads).family)

private def codeInMotive : CheckedCode (host heads) (openedErase (anchor heads)) (.variable 4) :=
  (codeBeforeMotive heads).weaken (binderWeakening heads) (openMap heads) (opening_square (anchor heads))

private abbrev motiveScope := openedScope (anchor heads)
private abbrev motiveErase := openedErase (anchor heads)
private abbrev extAfter := (after heads).openExternal external
private abbrev argumentProjection := (arguments (motiveScope heads) external (motiveErase heads)).family.projection
private abbrev extMotiveErase := (retain (motiveScope heads) external (motiveErase heads)).value

private theorem motive_external_square :
    (argumentProjection heads).thenMap (motiveErase heads) =
      (extMotiveErase heads).thenMap (ScopeWeakening.external (motiveScope heads) external).map :=
  (Map.equal_of_apply_eq (retain (motiveScope heads) external (motiveErase heads)).over).symm

private def openedBody : CheckedCode (host heads) (scope := (motiveScope heads).underExternal external) (extMotiveErase heads) (.variable 4) :=
  (codeInMotive heads).weaken (ScopeWeakening.external (motiveScope heads) external)
    (argumentProjection heads) (motive_external_square heads)

private theorem body_lookup : (extAfter heads).codes (.variable 4) = some (openedBody heads) := by
  let prior := (currentReader heads).environment
  have readOriginal : prior.locals 2 = some (codeBeforeMotive heads) := rfl
  have retained := prior.locals.weaken_lookup (binderWeakening heads) (openMap heads) (opening_square (anchor heads)) 2
  rw [readOriginal] at retained
  have motiveRead : (after heads).environment.locals 4 = some (codeInMotive heads) := retained
  have externalRead := (after heads).environment.locals.weaken_lookup (ScopeWeakening.external (motiveScope heads) external)
    (argumentProjection heads) (motive_external_square heads) 4
  rw [motiveRead] at externalRead
  have final : (extAfter heads).environment.locals 4 = some (openedBody heads) := externalRead
  exact (congrArg (fun result => result.orElse (fun _ => (extAfter heads).environment.codes (.variable 4))) final).trans rfl

/-- Rechecking the written product body reads the original universe
    variable after the function, suffix and motive extensions. -/
theorem opened_body_reads (depth : Nat) :
    readCode depth (extAfter heads) (.variable 4) = some (openedBody heads) :=
  readCode_variable (extAfter heads) depth 4 (body_lookup heads)

private theorem declared_product :
    (state heads).accepted.declaredProductAt 1 = some ⟨7, .variable 2⟩ := by
  have present : 1 < (state heads).written.length := by
    change 1 < 3
    decide
  apply (state heads).accepted.declaredProductAt_replays 1 present
  exact ProductSource.ofFieldSuffix_replays (reference heads) 0 (token := 7) (body := .variable 0) rfl

/-- The default reader obtains the shifted product directly from the
    actual history and still sees it after the external opening. -/
theorem opened_product_source :
    (after heads).productSources 3 = some ⟨7, .variable 4⟩ := by
  exact ((currentReader heads).productSources_openCode (anchor heads) 1).trans
    (congrArg (fun reading => reading.map (fun source => source.weaken 2)) (declared_product heads))

/-- The exact native head and the selected product predicate are the two
    compatibility requirements of the current scoped application. -/
structure Compatible where
  formed : (sourceCode (scope := motiveScope heads) external (openedBody heads).code).name =
    (openedFunction heads).ordinaryCode
  selected : (host heads).smallProduct (motiveScope heads).total (openedFunction heads).ordinaryCode =
    some ⟨smallProduct (scope := motiveScope heads) (domain := external) (openedBody heads).code, formed⟩
  shown : functionDisplayMatches (openedFunction heads) external (openedBody heads).code (openedBody heads).witness formed

def applicationSource : RawTerm := .infinitaryApply (.variable 3) 4

/-- The chosen output is the actual native/displayed cut at the external numeral. -/
def cut (chosen : Compatible heads) : Reading (host heads) (motiveErase heads) applicationSource :=
  applyCanonical (openedFunction heads) external (openedBody heads).code (openedBody heads).witness
    chosen.formed (numeral _ 4) (token := 4) rfl chosen.selected chosen.shown

/-- Under the exact head and predicate checks, the default scoped
    evaluator runs the inherited function and the historical codomain. -/
theorem opened_application (chosen : Compatible heads) (depth : Nat) :
    readMember depth (after heads) applicationSource = some (cut heads chosen) := by
  apply readMember_infinitaryApply (after heads) depth (opened_function_reads heads depth)
  refine ((after heads).readInfinitaryApplication_variable (openedFunction heads) 4 (opened_product_source heads)).trans ?_
  have bodyRead := readHistoricalProductBody_variable (extAfter heads) 4 (body_lookup heads)
  have current := readCanonicalInfinitaryApplyFrom_replays
    (fun domain body => readHistoricalProductBody ((after heads).openExternal domain) body)
    (openedFunction heads) ⟨7, .variable 4⟩ 4 rfl bodyRead chosen.formed chosen.selected (numeral _ 4) rfl chosen.shown
  rw [current]
  rfl

theorem opened_application_native (chosen : Compatible heads) :
    RawTerm.elaborate (host heads) (motiveScope heads) applicationSource = some (cut heads chosen).lexical :=
  (cut heads chosen).checked

theorem opened_application_code (chosen : Compatible heads) :
    (cut heads chosen).ordinaryCode =
      (cutCode (scope := motiveScope heads) external (openedBody heads).code (numeral _ 4)).name :=
  rfl

/-- The numeral cut inhabits the inherited universe code because this
    particular historical codomain does not depend on the numeral. -/
theorem opened_application_inherited_code (chosen : Compatible heads) :
    (cut heads chosen).ordinaryCode = (codeInMotive heads).code.name := by
  let nativeArgument := sourceArgument (motiveScope heads) external (numeral _ 4)
  have retained : (openedBody heads).code.name =
      (ScopeWeakening.external (motiveScope heads) external).map.thenMap (codeInMotive heads).code.name :=
    (Classical.choose_spec
      ((ScopeWeakening.external (motiveScope heads) external).variable_code (codeInMotive heads).checked)).2
  exact (opened_application_code heads chosen).trans
    ((congrArg nativeArgument.term.name.thenMap retained).trans
      (Map.equal_of_apply_eq fun entry => congrArg (codeInMotive heads).code.name.apply (nativeArgument.over entry)))

private theorem core_section_code {scope : Scope.{0}} {P : Context.{0}} {over : Map P scope.total} {source : RawTerm}
    (code : Term scope.total russellUniverse.{0}) (witness : CodeWitness (over.thenMap code.name))
    (member : MemberAt code.name)
    (accepted : RawTerm.elaborate (host heads) scope source = some (.core (.member _ member)))
    (shown : Map P (Reading.coreDomain code witness member).family.total)
    (projects : shown.thenMap (Reading.coreDomain code witness member).family.projection = Map.identityMap P) :
    (Reading.ofCoreSection code witness member accepted shown projects).displayedCode =
      (Reading.coreDomain code witness member).codeAt :=
  congrArg (fun parameter => parameter.thenMap (Reading.coreDomain code witness member).codeAt) projects

theorem opened_application_predicate (chosen : Compatible heads) :
    (cut heads chosen).displayedCode =
      applicationCode (motiveErase heads) external (openedBody heads).code (openedBody heads).witness
        (selectedFunction (openedFunction heads) external (openedBody heads).code chosen.formed) (numeral _ 4) := by
  unfold cut applyCanonical
  refine (core_section_code heads _ _ _ _ _ _).trans ?_
  exact (canonicalApplication_code (openedFunction heads) external (openedBody heads).code (openedBody heads).witness
    chosen.formed (numeral _ 4)).symm

namespace NativeOrigin

open SignatureKaposiKovacsSyntax (ExternalTheory)
open SignatureKaposiKovacsDisplayedUniverse (genericCode)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain)
open SignatureExternalProducts (Product)
open SignatureLexicalTypeClosure (Value)
open BoundSides (CubeSub)

private def noHeads (X : Context.{0}) (code : Map X russellUniverse.{0}) : Option (ProductHead code) := none

/-- The native product recognized by the original declaration. -/
def product : Product original.total := smallProduct (productBody noHeads).code

private theorem original_product_data (reader : ∀ X : Context.{0}, (code : Map X russellUniverse.{0}) → Option (ProductHead code)) :
    smallProduct (productBody reader).code = product := by
  have hostIndependent : RawTerm.code (host reader) extOriginal (.variable 0) =
      RawTerm.code (host noHeads) extOriginal (.variable 0) := rfl
  have body := Option.some.inj ((productBody reader).checked.symm.trans
    (hostIndependent.trans (productBody noHeads).checked))
  exact congrArg (smallProduct (scope := original) (domain := external)) body

private theorem original_product_name (reader : ∀ X : Context.{0}, (code : Map X russellUniverse.{0}) → Option (ProductHead code)) :
    (originalProduct reader).code.name = product.form.name :=
  congrArg (fun formed => formed.form.name) (original_product_data reader)

theorem original_body_name :
    product.body.name = product.domain.family.projection.thenMap (genericCode initial).name :=
  (Classical.choose_spec
    ((ScopeWeakening.external original external).variable_code (originalCode noHeads).checked)).2

private abbrev Key := (X : Context.{0}) × Map X russellUniverse.{0}
private abbrev originalKey : Key := ⟨original.total, product.form.name⟩

/-- The fixture registry supplies the original actual product at its precise code key. -/
def resolveHeads (context : Context.{0}) (code : Map context russellUniverse.{0}) : Option (ProductHead code) := by
  classical
  exact if exactKey : originalKey = ⟨context, code⟩ then
    some (cast (congrArg (fun key : Key => ProductHead key.2) exactKey) ⟨product, rfl⟩)
  else none

def originalHead : ProductHead (originalProduct resolveHeads).code.name :=
  ⟨product, (original_product_name resolveHeads).symm⟩

private theorem matching_head {code : Map original.total russellUniverse.{0}} (same : product.form.name = code) :
    resolveHeads original.total code = some ⟨product, same⟩ := by
  subst code
  unfold resolveHeads
  rw [dite_eq_left rfl]
  rfl

theorem heads_at_origin :
    resolveHeads original.total (originalProduct resolveHeads).code.name = some originalHead :=
  matching_head (original_product_name resolveHeads).symm

private def emptyDisplayed : Displayed.{0,0} (representable 0) where
  fibre := fun _ => Empty
  restrict := fun value _ => nomatch value
  identity := fun value => nomatch value
  compose := fun value _ _ => nomatch value
  congruent := fun value _ _ _ => nomatch value

private def emptyCode : RussellCode.{0} 0 where
  family := emptyDisplayed
  kan := {
    compose := fun box _ => nomatch box.cap.2
    atUpper := fun box _ => nomatch box.cap.2
    natural := fun box _ _ => nomatch box.cap.2
    full := fun box _ _ => nomatch box.cap.2 }

private def emptyPoint : original.total.At 0 := ⟨⟨()⟩, emptyCode⟩

private theorem none_at_empty :
    ¬ Nonempty ((Russell.decodeFibrant product.form.name).family.fibre emptyPoint) := by
  rintro ⟨member⟩
  let typed : (SmallDisplayedProducts.fibrant product.domain product.codomain).family.fibre emptyPoint :=
    cast (congrArg (fun family => family.family.fibre emptyPoint) product.form_decodes) member
  let argument := sourceArgument original external (numeral _ 0)
  let numeralArgument := argument.term.name.apply emptyPoint
  have named : product.domain.family.projection.apply numeralArgument = original.total.restrict emptyPoint CubeSub.identity :=
    (argument.over emptyPoint).trans (original.total.identity emptyPoint).symm
  let retained := typed.encode.apply CubeSub.identity numeralArgument named
  have fixed : retained.1 = numeralArgument := typed.encode.atArgument CubeSub.identity numeralArgument named
  have codeEmpty : product.body.name.apply numeralArgument = emptyCode :=
    (congrArg (fun map => map.apply numeralArgument) original_body_name).trans
      (congrArg (genericCode initial).name.apply (argument.over emptyPoint))
  have provedEmpty : product.body.name.apply retained.1 = emptyCode :=
    (congrArg product.body.name.apply fixed).trans codeEmpty
  exact Empty.elim (cast (congrArg (fun code : RussellCode.{0} 0 => code.family.fibre (genericCube 0)) provedEmpty) retained.2)

private def HasVertexMembers (key : Key) : Prop :=
  ∀ point : key.1.At 0, Nonempty ((Russell.decodeFibrant key.2).family.fibre point)

private theorem inhabited_key_of_section {X : Context.{0}} {code : Map X russellUniverse.{0}}
    (value : MemberAt code) : HasVertexMembers ⟨X, code⟩ := by
  intro point
  exact ⟨cast (congrArg (Russell.decodeFibrant code).family.fibre (value.atParameter point))
    (value.term.name.apply point).2⟩

/-- The original registry does not match the opened key. The original
    product can specialize to the empty code, and the retained function
    supplies a member of every vertex fibre of its opened code. -/
private theorem not_origin_key : originalKey ≠ ⟨(motiveScope resolveHeads).total, (openedFunction resolveHeads).ordinaryCode⟩ := by
  intro equal
  have actual := inhabited_key_of_section (openedFunction resolveHeads).ordinaryMember
  exact none_at_empty ((equal.symm ▸ actual : HasVertexMembers originalKey) emptyPoint)

private theorem heads_miss {context : Context.{0}} {code : Map context russellUniverse.{0}}
    (different : originalKey ≠ ⟨context, code⟩) : resolveHeads context code = none := by
  unfold resolveHeads
  rw [dite_eq_right different]

theorem heads_after_opening :
    resolveHeads (motiveScope resolveHeads).total (openedFunction resolveHeads).ordinaryCode = none :=
  heads_miss not_origin_key

abbrev scope := motiveScope resolveHeads
abbrev exampleHost := host resolveHeads
abbrev function := openedFunction resolveHeads
abbrev lexicalChange := function.change
abbrev originalTerm := (originalProduct resolveHeads).code
abbrev declarationBody := productBody resolveHeads
abbrev displayedErase := motiveErase resolveHeads
abbrev checkedReader := after resolveHeads

theorem actual_function_reads (depth : Nat) :
    readMember depth checkedReader (.variable 3) = some function :=
  opened_function_reads resolveHeads depth

theorem actual_product_source : checkedReader.productSources 3 = some ⟨7, .variable 4⟩ :=
  opened_product_source resolveHeads

theorem product_is_original : smallProduct (productBody resolveHeads).code = product :=
  original_product_data resolveHeads

theorem lexical_at_origin :
    function.lexical = .bound ⟨original.total, .decoded originalTerm, lexicalChange⟩ function.term function.atChange :=
  rfl

theorem native_domain :
    external.reindex scope.parameters = product.domain.reindex lexicalChange := by
  have parameters : lexicalChange.thenMap original.parameters = scope.parameters :=
    Map.equal_of_apply_eq fun _ => rfl
  exact (congrArg external.reindex parameters.symm).trans
    (external.reindex_compose original.parameters lexicalChange).symm

private abbrev externalArgument := numeral original.base 4

def selectedArgument : Argument (product.domain.reindex lexicalChange) :=
  native_domain ▸ ExternalTheory.pullArgument scope.parameters externalArgument

def inheritedCutCode : Map scope.total russellUniverse.{0} :=
  selectedArgument.term.name.thenMap (product.reindex lexicalChange).body.name

def nativeResult : MemberAt inheritedCutCode :=
  product.headAlong lexicalChange (congrArg lexicalChange.thenMap originalHead.formed)
    function.ordinaryMember selectedArgument

theorem current_branch_misses :
    exampleHost.smallApply scope function.lexical 4 = none := by
  unfold SignatureKaposiKovacsSyntax.Host.smallApply
  have externalRead : exampleHost.external.term scope.base 4 = some ⟨external, externalArgument⟩ := rfl
  have erases := function.erases
  simp only [Option.bind_eq_bind, externalRead, Option.bind_some, erases]
  have missing : exampleHost.smallProduct scope.total function.ordinaryCode = none := heads_after_opening
  rw [missing]
  rfl

theorem origin_branch_reads :
    exampleHost.smallApplyAtOrigin scope function.lexical 4 =
      some (.core (.member inheritedCutCode nativeResult)) := by
  rw [lexical_at_origin]
  apply (exampleHost.smallApplyAtOrigin_iff scope originalTerm lexicalChange function.term function.atChange
    4 _).mpr
  exact ⟨external, externalArgument, originalHead, native_domain, rfl, heads_at_origin, rfl⟩

/-- The actual opened raw application goes through the declaration's
    original head after the current-scope code lookup fails. -/
theorem opened_native_application :
    RawTerm.elaborate exampleHost scope applicationSource = some (.core (.member inheritedCutCode nativeResult)) :=
  RawTerm.infinitary_apply_of_origin exampleHost scope function.checked current_branch_misses origin_branch_reads


abbrev inheritedType := codeInMotive resolveHeads

private theorem inherited_type_name : inheritedType.code.name = lexicalChange.thenMap (genericCode initial).name := by
  let first := ScopeWeakening.bind original (functionType resolveHeads)
  let second := ScopeWeakening.bind (previous resolveHeads) .universeType
  let third := binderWeakening resolveHeads
  have atFirst := (Classical.choose_spec (first.variable_code (originalCode resolveHeads).checked)).2
  have atSecond := (Classical.choose_spec (second.variable_code (codeAfterFunction resolveHeads).checked)).2
  have atThird := (Classical.choose_spec (third.variable_code (codeBeforeMotive resolveHeads).checked)).2
  exact atThird.trans (congrArg third.map.thenMap (atSecond.trans (congrArg second.map.thenMap atFirst)))

/-- The full native cut inhabits the inherited universe code A in the opened context. -/
theorem opened_application_returns_inherited :
    inheritedCutCode = inheritedType.code.name := by
  let argumentMap := (product.domain.family.reindexFamilyMap lexicalChange)
  have params : (selectedArgument.term.name.thenMap argumentMap.value).thenMap product.domain.family.projection = lexicalChange := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (argumentMap.over (selectedArgument.term.name.apply point)).trans
      (congrArg lexicalChange.apply (selectedArgument.over point))
  have code : inheritedCutCode =
      ((selectedArgument.term.name.thenMap argumentMap.value).thenMap product.domain.family.projection).thenMap
        (genericCode initial).name :=
    congrArg (selectedArgument.term.name.thenMap argumentMap.value).thenMap original_body_name
  exact code.trans ((congrArg (fun map => map.thenMap (genericCode initial).name) params).trans inherited_type_name.symm)

/-- The numeral is read in the external context and projects to the
    original argument at the actual historical native parameters. -/
theorem selected_argument_projection :
    selectedArgument.term.name.thenMap (product.domain.family.reindexFamilyMap lexicalChange).value =
      lexicalChange.thenMap (sourceArgument original external externalArgument).term.name :=
  ExternalTheory.pulledArgument_to_origin external original.parameters lexicalChange scope.parameters
    (Map.equal_of_apply_eq fun _ => rfl) native_domain externalArgument

/-- The actual earlier checked body specifies this exact native product. -/
abbrev declaredProduct : Product original.total := smallProduct declarationBody.code

private theorem product_head_eq {X : Context.{v}} {code : Map X russellUniverse.{v}}
    (first next : ProductHead code) (same : first.product = next.product) : first = next := by
  cases first
  cases next
  cases same
  rfl

theorem heads_at_declared_product :
    resolveHeads original.total originalTerm.name = some ⟨declaredProduct, rfl⟩ := by
  exact heads_at_origin.trans
    (congrArg some (product_head_eq originalHead ⟨declaredProduct, rfl⟩ product_is_original.symm))

def declaredCutCode : Map scope.total russellUniverse.{0} :=
  selectedArgument.term.name.thenMap (declaredProduct.reindex lexicalChange).body.name

def declaredResult : MemberAt declaredCutCode :=
  declaredProduct.applyAlong lexicalChange function.ordinaryMember selectedArgument

theorem origin_branch_reads_declared :
    exampleHost.smallApplyAtOrigin scope function.lexical 4 =
      some (.core (.member declaredCutCode declaredResult)) := by
  rw [lexical_at_origin]
  apply (exampleHost.smallApplyAtOrigin_iff scope originalTerm lexicalChange function.term function.atChange
    4 _).mpr
  exact ⟨external, externalArgument, ⟨declaredProduct, rfl⟩, native_domain, rfl, heads_at_declared_product, rfl⟩

/-- The native kernel returns the cut of the exact declared product and
    its retained bound operand. -/
theorem opened_native_application_declared :
    RawTerm.elaborate exampleHost scope applicationSource = some (.core (.member declaredCutCode declaredResult)) :=
  RawTerm.infinitary_apply_of_origin exampleHost scope function.checked current_branch_misses origin_branch_reads_declared

end NativeOrigin

namespace DisplayedOrigin

open NativeOrigin (exampleHost resolveHeads declarationBody displayedErase checkedReader function lexicalChange
  actual_function_reads actual_product_source heads_after_opening scope selectedArgument selected_argument_projection
  declaredProduct declaredCutCode declaredResult opened_native_application_declared opened_native_application
  opened_application_returns_inherited inheritedType)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (ProductOrigin retained_native_universal applyRetainedAlong)
open SignatureKaposiKovacsDisplayedExternal (retain)

private def origin : ProductOrigin exampleHost :=
  ⟨original, _, originalErase, 7, .variable 0, external, external_checked resolveHeads, declarationBody⟩

private theorem original_body :
    ProductOrigin.bodyAt (productReader resolveHeads) (sort resolveHeads).locals external (.variable 0) =
      some declarationBody :=
  ProductOrigin.body_variable _ _ _ 0 (code := originalCode resolveHeads) rfl

/-- The typed original product comes from the compiler that really
accepted the declaration, and survives the actual suffix and opening. -/
theorem opened_origin_reads : checkedReader.productOrigins 3 = some origin := by
  have found : (state resolveHeads).accepted.declaredProductOriginAt 1 = some origin := by
    apply (state resolveHeads).accepted.declaredProductOriginAt_replays 1 (by decide)
    exact ProductOrigin.ofFieldSuffix_replays (reference resolveHeads) rfl (external_checked resolveHeads)
      original_body (product_reader resolveHeads)
  exact ((currentReader resolveHeads).productOrigins_openCode (anchor resolveHeads) 1).trans found

private def input : ProductOrigin.Input origin displayedErase (.variable 3) :=
  ⟨lexicalChange, function.term, function.atChange, function.checked, function.site,
    fieldValue (functionType resolveHeads) originalErase, function.displayed, function.reads⟩

private theorem exact_input : input.reading = function := rfl


private def argument : Argument origin.domain := numeral _ 4

private theorem literal_argument :
    (input.bodyParameter argument).thenMap (retain origin.scope origin.domain origin.over).value =
      displayedErase.thenMap (declaredProduct.originalArgument lexicalChange selectedArgument) :=
  (input.argument_reads argument).trans (congrArg displayedErase.thenMap selected_argument_projection.symm)

private theorem literal_code :
    input.resultName argument = displayedErase.thenMap declaredCutCode :=
  congrArg (fun map => map.thenMap declarationBody.code.name) literal_argument

private theorem literal_value :
    input.bodyValue argument = (input.resultDomain argument declaredResult literal_code).universal :=
  retained_native_universal origin.over origin.domain origin.body.code origin.body.witness input.value
    input.displayed argument displayedErase lexicalChange function.ordinaryMember selectedArgument literal_argument
    input.function_reads

/-- The displayed cut uses the original compiled body predicate at
the value returned by the native fallback. -/
def displayedCut : Reading exampleHost displayedErase applicationSource :=
  input.result argument declaredResult literal_code opened_native_application_declared literal_value

theorem displayed_cut_uses_original :
    displayedCut = applyRetainedAlong origin.over origin.domain origin.body.code origin.body.witness
      input.value input.displayed argument displayedErase lexicalChange function.ordinaryMember selectedArgument
      literal_argument input.function_reads opened_native_application_declared := rfl

/-- The default reader computes the actual cut even when the
current-scope head is absent. The fixture has no compatibility premise. -/
theorem opened_displayed_application (depth : Nat) :
    readMember depth checkedReader applicationSource = some displayedCut := by
  apply readMember_infinitaryApply checkedReader depth (actual_function_reads depth)
  rw [checkedReader.readInfinitaryApplication_of_origin function 4 actual_product_source opened_origin_reads
    heads_after_opening, ← exact_input]
  apply ProductOrigin.readApplication_replays input
  exact input.readApplication_replays argument rfl declaredResult opened_native_application_declared literal_code literal_value

theorem opened_displayed_native :
    RawTerm.elaborate exampleHost scope applicationSource = some displayedCut.lexical :=
  displayedCut.checked

theorem opened_displayed_type : displayedCut.ordinaryCode = inheritedType.code.name := by
  have same := SignatureSurface.Synthesized.member.inj (SignatureLexicalTypeClosure.Value.core.inj
    (Option.some.inj (opened_native_application_declared.symm.trans opened_native_application)))
  exact same.1.trans opened_application_returns_inherited

theorem opened_displayed_predicate :
    displayedCut.displayedCode =
      applicationCode origin.over origin.domain origin.body.code origin.body.witness
        (SignatureKaposiKovacsDisplayedInfinitaryCodes.retainedFunction origin.over origin.domain origin.body.code
          origin.body.witness input.value input.displayed) argument :=
  input.result_code argument declaredResult literal_code opened_native_application_declared literal_value

end DisplayedOrigin
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedOpenedInfinitaryApplyExample
