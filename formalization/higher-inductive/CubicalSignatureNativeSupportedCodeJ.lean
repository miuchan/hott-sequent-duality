import CubicalSignatureNativeRawLocalizedCodeJPositive
import CubicalSignatureNativePrefixFillerMotiveBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeSupportedCodeJ

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeJSource (Elimination)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism pullback left right square)
open SignatureNativePrefixShapePullbacks (compatibility_pullback path_pullback)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixFillerArities (fillers request lower argument whole upper argumentUniform upper_over)
open SignatureNativePrefixFillerMotiveBaseChange (selected selectedBox)
open SignatureNativePrefixDecodedMemberSites (pulledTotal pulledProjection liftValue liftValue_over lifted_name)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized evaluate_section)
open SignatureBasedSourceReindex (kernel_member_chart universeRead)
open SignatureNativePrefixRawCodeElimination (jCode jMember)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal classify_decoded)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}}
  {start motive method reached proof : RawTerm}

private abbrev motiveData (found : Elimination host scope start motive method reached proof) := found.fixed.premises.data

/-- The original lexical meaning of an already checked code J can be
    observed on supported arities. Its motive, method and proof are
    still the components of the same original kernel call. -/
structure Geometry (found : Elimination host scope start motive method reached proof) where
  input : Shape P.paths
  inputSupported : P.Supported input
  sourceChart : ∀ X, Map (input.space X) scope.total
  opened : Shape P.paths
  openedSupported : P.Supported opened
  motiveChart : ∀ X, Map (opened.space X) found.binder.scope
  call : Morphism input opened
  call_reads : ∀ X, (call.map X).thenMap (motiveChart X) =
    (sourceChart X).thenMap found.selected.arguments.identity
  prior : Morphism opened input
  prior_reads : ∀ X, (motiveChart X).thenMap found.binder.forget =
    (prior.map X).thenMap (sourceChart X)
  refl : Morphism input opened
  contraction : Morphism opened (pathShape opened)
  contraction_lower : contraction.thenMap (endpointMorphism opened false) = prior.thenMap refl
  contraction_upper : contraction.thenMap (endpointMorphism opened true) = Morphism.id opened
  contraction_reads : ∀ X {d : Nat} (value : (opened.space X).At d),
    (motiveChart X).apply ((contraction.map X).apply value) =
      found.binder.pointed.contraction ((motiveChart X).apply value)
  display : Endpoint opened
  motion : Motions display
  matching : EndpointSupport P display
  chosen : ∀ X, (motiveData found).family.reindex (motiveChart X) = display.family X

variable {found : Elimination host scope start motive method reached proof} (geometry : Geometry (P := P) found)

/-- Same originally chosen family and Kan operations as the lexical
    motive, presented through the actual opening chart. -/
def readMotive (X : P.models.Obj) :
    FamilyMap (geometry.display.family X).family.projection (motiveData found).family.family.projection
      (geometry.motiveChart X) :=
  (motiveData found).family.family.realizedMap (geometry.motiveChart X) (congrArg Fibrant.family (geometry.chosen X))

private theorem realizesKan {A D : Context.{u}} (old : Fibrant.{u+1,u} D) (name : Map A D)
    {chosen : Fibrant.{u+1,u} A} (fits : old.reindex name = chosen) :
    (old.family.realizedMap name (congrArg Fibrant.family fits)).Preserves chosen.kan old.kan := by
  cases fits
  exact (old.family.reindexLift name).liftKan_preserves old.kan

theorem readMotive_preserves (X : P.models.Obj) :
    (readMotive geometry X).Preserves (geometry.display.family X).kan (motiveData found).family.kan :=
  realizesKan (motiveData found).family (geometry.motiveChart X) (geometry.chosen X)

abbrev motiveTotal := total geometry.display geometry.motion
abbrev over := projection geometry.display geometry.motion

/-- A checked method is realized at the actual reflexivity part of the
    opening, with its original lexical method read. -/
structure Method where
  value : Morphism geometry.input (motiveTotal geometry)
  over : value.thenMap (over geometry) = geometry.refl
  reads : ∀ X, (value.map X).thenMap (readMotive geometry X).value =
    (geometry.sourceChart X).thenMap (motiveData found).method

variable (methodRead : Method geometry)

private abbrev cap := geometry.prior.thenMap methodRead.value

private theorem starts :
    (cap geometry methodRead).thenMap (over geometry) =
      geometry.contraction.thenMap (endpointMorphism geometry.opened false) :=
  (congrArg geometry.prior.thenMap methodRead.over).trans geometry.contraction_lower.symm

private abbrev fills := fillers (over geometry) (cap geometry methodRead) geometry.contraction (starts geometry methodRead)
private abbrev denominator := argument (over geometry) (cap geometry methodRead) geometry.contraction (starts geometry methodRead)
private abbrev wholeFill := whole (over geometry) (cap geometry methodRead) geometry.contraction (starts geometry methodRead)
private abbrev value := upper (over geometry) (cap geometry methodRead) geometry.contraction (starts geometry methodRead)

private theorem value_over : (value geometry methodRead).thenMap (over geometry) = denominator geometry methodRead :=
  (upper_over _ _ _ _).trans ((congrArg (denominator geometry methodRead).thenMap geometry.contraction_upper).trans
    (Morphism.ext (funext fun _ => rfl)))

private abbrev chosenAt (X : P.models.Obj) :=
  selected (over geometry) (cap geometry methodRead) geometry.contraction (starts geometry methodRead) X
    (geometry.display.family X).kan

private theorem box_reads (X : P.models.Obj) {d : Nat} (point : (geometry.opened.space X).At d) :
    (readMotive geometry X).mapBox
      (selectedBox (over geometry) (cap geometry methodRead) geometry.contraction (starts geometry methodRead) X point) =
    (motiveData found).decoded.motive.box ((geometry.motiveChart X).apply point) := by
  apply Box.ext_components
  · exact geometry.contraction_reads X point
  · rfl
  · exact (congrArg (fun m => m.apply ((geometry.prior.map X).apply point)) (methodRead.reads X)).trans
      (congrArg (motiveData found).method.apply (congrArg (fun m => m.apply point) (geometry.prior_reads X)).symm)
  · intro e sub _ onFace
    exact (Extent.empty_elim onFace).elim

/-- The selected whole fill is literally the original lexical kernel
    fill. No chart-wise univalence or change of chosen operation is used. -/
theorem whole_reads (X : P.models.Obj) {d : Nat} (point : (geometry.opened.space X).At d) :
    (readMotive geometry X).value.apply
      (((wholeFill geometry methodRead).map X).apply ((chosenAt geometry methodRead X).apply point)) =
      (motiveData found).decoded.motive.filler ((geometry.motiveChart X).apply point) := by
  let box := selectedBox (over geometry) (cap geometry methodRead) geometry.contraction (starts geometry methodRead) X point
  exact (FamilyMap.Preserves.filling (readMotive geometry X) (readMotive_preserves geometry X)
    (fun _ => ⟨.literal 0 false, rfl⟩) box (Extent.empty_allowed d)).trans
      ((motiveData found).family.kan.cchmFilling.fill_equal (box_reads geometry methodRead X point) _ _)

private theorem chosen_value (X : P.models.Obj) {d : Nat} (point : (geometry.opened.space X).At d) :
    (readMotive geometry X).value.apply
      (((value geometry methodRead).map X).apply ((chosenAt geometry methodRead X).apply point)) =
      (motiveData found).decoded.motive.eliminate ((geometry.motiveChart X).apply point) := by
  let line := ((wholeFill geometry methodRead).map X).apply ((chosenAt geometry methodRead X).apply point)
  exact (((readMotive geometry X).value.natural line (CubeSub.close true)).symm.trans
    (congrArg (fun cube => (motiveData found).family.family.total.restrict cube (CubeSub.close true))
      (whole_reads geometry methodRead X point))).trans
        ((motiveData found).family.kan.cchmFilling.upper
          ((motiveData found).decoded.motive.box ((geometry.motiveChart X).apply point)) (Extent.empty_allowed d))

private def fillerResolution : Resolution geometry.opened where
  arity := fills geometry methodRead
  toArgument := denominator geometry methodRead
  uniform X := argumentUniform (over geometry) (cap geometry methodRead) geometry.contraction
    (starts geometry methodRead) X ((geometry.display.family X).kan)

abbrev resolution := SignatureNativeResolutionLocalization.reindex (fillerResolution geometry methodRead) geometry.call
abbrev resultDisplay := reindex geometry.display geometry.call
abbrev resultTotal := pulledTotal geometry.display geometry.motion geometry.call

private abbrev evaluated :=
  (right geometry.call (denominator geometry methodRead)).thenMap (value geometry methodRead)

private theorem evaluated_over :
    (evaluated geometry methodRead).thenMap (over geometry) =
      (resolution geometry methodRead).toArgument.thenMap geometry.call :=
  (congrArg (right geometry.call (denominator geometry methodRead)).thenMap (value_over geometry methodRead)).trans
    (Morphism.ext (funext fun X => (square _ _ X).symm))

/-- Read every complete filler as a strict member of the actual
    substituted motive, including its complete model motion. -/
def operand : Morphism (resolution geometry methodRead).arity (resultTotal geometry) :=
  liftValue geometry.display geometry.motion geometry.call (resolution geometry methodRead).toArgument
    (evaluated geometry methodRead) (evaluated_over geometry methodRead)

theorem operand_over :
    (operand geometry methodRead).thenMap (pulledProjection geometry.display geometry.motion geometry.call) =
      (resolution geometry methodRead).toArgument :=
  liftValue_over _ _ _ _ _ _

def roof : Roof geometry.input (resultTotal geometry) :=
  ⟨resolution geometry methodRead, operand geometry methodRead⟩

private def pullbackSupported {L R D : Shape P.paths} (l : Morphism L D) (r : Morphism R D)
    (first : P.Supported L) (next : P.Supported R) (base : P.Supported D) : P.Supported (pullback l r) :=
  fun a b fib => compatibility_pullback (P.pullback a b fib).1.cone l r (first a b fib) (next a b fib) (base a b fib)

private def pathSupported {D : Shape P.paths} (supported : P.Supported D) : P.Supported (pathShape D) :=
  fun a b fib => path_pullback (P.pullback a b fib).1.cone (supported a b fib)

/-- Both selected matching pullbacks for a complete relative filler
    follow from the three original supported arities. -/
def fillerSupported {S V D : Shape P.paths} (over : Morphism V D) (cap : Morphism S V)
    (trace : Morphism S (pathShape D)) (starts : cap.thenMap over = trace.thenMap (endpointMorphism D false))
    (source : P.Supported S) (values : P.Supported V) (base : P.Supported D) :
    P.Supported (fillers over cap trace starts) :=
  pullbackSupported (request over cap trace starts) (lower over) source (pathSupported values)
    (pullbackSupported over (endpointMorphism D false) values (pathSupported base) base)

/-- The actual chosen cone of the occurrence is obtained from the
    supported cap, path and motive cones by two literal pullbacks. -/
def resolutionSupported : P.Supported (resolution geometry methodRead).arity :=
  let opened : P.Supported geometry.opened := geometry.openedSupported
  let filler : P.Supported (fills geometry methodRead) :=
    fillerSupported (over geometry) (cap geometry methodRead) geometry.contraction (starts geometry methodRead)
      opened geometry.matching opened
  pullbackSupported geometry.call (denominator geometry methodRead) geometry.inputSupported filler opened

def resultSupported : P.Supported (resultTotal geometry) :=
  reindexSupport geometry.call geometry.display geometry.inputSupported geometry.openedSupported geometry.matching

/-- Select the kernel fill at a fixed object. All other complete
    fillers remain in the roof. -/
def selection (X : P.models.Obj) :
    Map (geometry.input.space X) ((resolution geometry methodRead).arity.space X) where
  apply p := ⟨(p, (chosenAt geometry methodRead X).apply ((geometry.call.map X).apply p)), rfl⟩
  natural p sub := Subtype.ext (Prod.ext rfl
    (((chosenAt geometry methodRead X).natural ((geometry.call.map X).apply p) sub).trans
      (congrArg (chosenAt geometry methodRead X).apply ((geometry.call.map X).natural p sub))))

theorem selection_over (X : P.models.Obj) :
    (selection geometry methodRead X).thenMap ((resolution geometry methodRead).toArgument.map X) =
      Map.identityMap _ := rfl

theorem localized_selection (X : P.models.Obj) :
    (evaluateLocalized X).map (roof geometry methodRead).localizedMap =
      Carrier.graph ((selection geometry methodRead X).thenMap ((operand geometry methodRead).map X)) :=
  evaluate_section (roof geometry methodRead) X (selection geometry methodRead X) (selection_over geometry methodRead X)

private theorem call_value (X : P.models.Obj) {d : Nat} (point : (geometry.input.space X).At d) :
    (readMotive geometry X).value.apply (((evaluated geometry methodRead).map X).apply
      ((selection geometry methodRead X).apply point)) =
      found.fixed.result.expression.compile.code.execute.apply ((geometry.sourceChart X).apply point) := by
  let opened := (geometry.call.map X).apply point
  let lexical := (geometry.sourceChart X).apply point
  have selectedArgument := (congrArg (fun map => map.apply point) (geometry.call_reads X)).trans
    (congrArg (fun arguments => arguments.identity.apply lexical) found.selected_arguments.symm)
  exact (chosen_value geometry methodRead X opened).trans
    ((congrArg (motiveData found).decoded.motive.eliminate selectedArgument).trans
      (congrArg (fun map => map.apply lexical) found.fixed.result.expression.compile.exactName).symm)

theorem resultFamily (X : P.models.Obj) :
    (Russell.decodeFibrant (jCode found)).reindex (geometry.sourceChart X) = (resultDisplay geometry).family X := by
  have named := found.result_code.trans
    (congrArg found.selected.arguments.identity.thenMap found.fixed.premises.code_exact.symm)
  exact (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg Russell.decodeFibrant ((congrArg (geometry.sourceChart X).thenMap named).trans
      (congrArg (fun m => m.thenMap (motiveData found).code) (geometry.call_reads X).symm))).trans
        ((Russell.decodeFibrant_reindex _ _).symm.trans
          ((Fibrant.reindex_compose (motiveData found).family (geometry.motiveChart X) (geometry.call.map X)).symm.trans
            (congrArg (fun family => family.reindex (geometry.call.map X)) (geometry.chosen X)))))

private def lexicalDisplay (X : P.models.Obj) :
    FamilyMap ((resultDisplay geometry).family X).family.projection
      (Russell.decodeFibrant (jCode found)).family.projection (geometry.sourceChart X) :=
  (Russell.decodeFibrant (jCode found)).family.realizedMap (geometry.sourceChart X) (congrArg Fibrant.family (resultFamily geometry X))

/-- The entire native result over any filler is read in the inferred
    dependent type of the original lexical call. -/
def read (X : P.models.Obj) :
    Map ((resolution geometry methodRead).arity.space X) (Russell.decodeFibrant (jCode found)).family.total :=
  ((operand geometry methodRead).map X).thenMap (lexicalDisplay geometry X).value

theorem read_base (X : P.models.Obj) :
    (read geometry methodRead X).thenMap (Russell.decodeFibrant (jCode found)).family.projection =
      ((resolution geometry methodRead).toArgument.map X).thenMap (geometry.sourceChart X) :=
  Map.equal_of_apply_eq fun point => ((lexicalDisplay geometry X).over ((operand geometry methodRead).map X |>.apply point)).trans
    (congrArg (geometry.sourceChart X).apply (congrArg (fun map => (map.map X).apply point) (operand_over geometry methodRead)))

private theorem selected_names (X : P.models.Obj) :
    ((selection geometry methodRead X).thenMap (read geometry methodRead X)).thenMap (universeRead (jCode found)) =
      (geometry.sourceChart X).thenMap ((jMember found).term.name.thenMap (universeRead (jCode found))) := by
  have lexicalNames := (congrArg (lexicalDisplay geometry X).value.thenMap (classify_decoded (jCode found)).symm).trans
    (ambient_universal _ _ _ (resultFamily geometry X))
  have motiveNames := (congrArg (readMotive geometry X).value.thenMap (classify_decoded (motiveData found).code).symm).trans
    (ambient_universal _ _ _ (geometry.chosen X))
  rw [read]
  calc
    _ = (selection geometry methodRead X).thenMap
        (((operand geometry methodRead).map X).thenMap (Russell.classifyTotal ((resultDisplay geometry).family X)).value) :=
      congrArg (fun m => (selection geometry methodRead X).thenMap
        (((operand geometry methodRead).map X).thenMap m)) lexicalNames
    _ = (selection geometry methodRead X).thenMap
        (((evaluated geometry methodRead).map X).thenMap (Russell.classifyTotal (geometry.display.family X)).value) :=
      congrArg (selection geometry methodRead X).thenMap (lifted_name _ _ _ _ _ _ X)
    _ = _ := by
      rw [← motiveNames, kernel_member_chart]
      apply Map.equal_of_apply_eq
      intro d point
      exact congrArg (universeRead (motiveData found).code).apply (call_value geometry methodRead X point)

/-- At the selected fill the complete dependent member is exactly the
    original checked lexical J output, with both coordinates retained. -/
theorem selected_read (X : P.models.Obj) :
    (selection geometry methodRead X).thenMap (read geometry methodRead X) =
      (geometry.sourceChart X).thenMap (jMember found).term.name := by
  apply Map.equal_of_apply_eq
  intro d point
  apply (Russell.decoded.reindexLift (jCode found)).ext
  · exact (congrArg (fun names => names.apply ((selection geometry methodRead X).apply point))
      (read_base geometry methodRead X)).trans ((jMember found).atParameter ((geometry.sourceChart X).apply point)).symm
  · exact congrArg (fun names => names.apply point) (selected_names geometry methodRead X)

end
end NatCubical.Glue.Sections.SignatureNativeSupportedCodeJ
