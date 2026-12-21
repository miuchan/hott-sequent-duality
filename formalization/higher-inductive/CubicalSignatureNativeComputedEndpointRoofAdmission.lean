import CubicalSignatureNativeComputedEndpointIdentityReads
import CubicalSignatureNativeHeadRoofAdmission
import CubicalSignatureNativeCodeProjectionUniform
import CubicalSignatureNativeDisplayMatchingCoverage

namespace NatCubical.Glue.Sections.SignatureNativeComputedEndpointRoofAdmission

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativeCodeProjectionUniform (Modelwise sourceUniform)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves reindex_preserves)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixCodeLineEndpointMatching (request matchingIso matchingIso_over)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawComputedJInstallation renaming Checked → Operand
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeComputedEndpointIdentityReads (Factor certify certify_endpoint line head)
open SignatureNativeHeadRoofAdmission (Admission installHead installHead_retains)
open SignatureNativeRawRoofInitiality (Model)
open SignatureNativeCodeVertexEmptiness (noCube_of_noVertex)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B}

section Matching

variable {D : Shape P.paths} (entry : Endpoint D)

/-- Uniform fillers for a single arrow use the actual, untruncated
    relative endpoint matching target, with the source arity retained. -/
abbrev OriginalMatching {X Y : P.models.Obj} (f : P.models.Hom X Y) :=
  UniformFillers (over := matchingMap (interpretedArrow entry f)) Cofibrations.original

/-- Terminal matching is tested on the written terminal arrows, which
    need not be in the earlier marking. -/
abbrev TerminalMatching := ∀ X : P.models.Obj, Nonempty (OriginalMatching entry (P.terminal.arrow X))

private def singletonUniform {A E : Context.{u}} {over : Map E A}
    (single : SingletonAlong over (Map.identityMap A)) :
    UniformFillers (over := over) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap A) {
    intoDomain := over
    backDomain := single.sectionMap
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := (single.chosen point).property
    domainCancel point := single.thin (over.apply point) (single.chosen (over.apply point)).property rfl
    baseCancel _ := rfl } (UniformFillers.identity _ _)

private def isoUniform {A E : Context.{u}} (e : Iso E A) :
    UniformFillers (over := e.forward) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap A) {
    intoDomain := e.forward
    backDomain := e.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := e.forward_backward
    domainCancel := e.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity _ _)

variable {X Y : P.models.Obj} (f : P.models.Hom X Y)
  (target : SingletonAlong (entry.family Y).family.projection (Map.identityMap (D.space Y)))

/-- At a singleton target the original relative matching object is
    exactly the original source arity, via its selected target section. -/
def singletonMatching : Iso (D.space X) (matchingTarget (interpretedArrow entry f)) where
  forward := ⟨fun point => ⟨(target.sectionMap.apply ((D.change f).apply point), point),
    (target.chosen ((D.change f).apply point)).property.symm⟩,
    fun point sub => Subtype.ext (Prod.ext (((D.change f).thenMap target.sectionMap).natural point sub) rfl)⟩
  backward := (D.change f).pullbackForget (entry.family Y).family.projection
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext
    (target.thin ((D.change f).apply point.val.2)
      (target.chosen ((D.change f).apply point.val.2)).property point.property.symm) rfl)

theorem singletonMatching_reads :
    (entry.family X).family.projection.thenMap (singletonMatching entry f target).forward =
      matchingMap (interpretedArrow entry f) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (target.thin _ (target.chosen ((D.change f).apply point.1)).property ((entry.change f).over point)) rfl)

include target in
/-- To a singleton target, absolute source fillings and original
    relative matching fillings supply one another. -/
theorem matching_iff_projection :
    Nonempty (OriginalMatching entry f) ↔
      Nonempty (UniformFillers (over := (entry.family X).family.projection) Cofibrations.original) :=
  ⟨fun found => ⟨sourceUniform entry f (singletonUniform target) (Classical.choice found)⟩,
    fun found => ⟨show UniformFillers (over := matchingMap (interpretedArrow entry f)) Cofibrations.original from
      (singletonMatching_reads entry f target) ▸
        (Classical.choice found).compose (isoUniform (singletonMatching entry f target))⟩⟩

theorem terminalMatching_iff
    (terminal : SingletonAlong (entry.family P.terminal.obj).family.projection
      (Map.identityMap (D.space P.terminal.obj))) :
    TerminalMatching entry ↔ Modelwise (P := P) entry :=
  ⟨fun uniform X => (matching_iff_projection entry (P.terminal.arrow X) terminal).mp (uniform X),
    fun fill X => (matching_iff_projection entry (P.terminal.arrow X) terminal).mpr (fill X)⟩

/-- A vacant fibre over an actual reached vertex forbids matching
    toward the singleton terminal fibre, independently of Kan. -/
theorem no_terminalMatching
    (terminal : SingletonAlong (entry.family P.terminal.obj).family.projection
      (Map.identityMap (D.space P.terminal.obj))) (X : P.models.Obj) (probe : (D.space X).At 0)
    (empty : ∀ value : (entry.family X).family.total.At 0,
      (entry.family X).family.projection.apply value = probe → False) :
    ¬ TerminalMatching entry := by
  intro fills
  let projection := Classical.choice (((terminalMatching_iff entry terminal).mp fills) X)
  let chosen := projection.contractedFibres
  exact empty (chosen.centre.apply probe) (chosen.sectionAt probe)

end Matching
section Factors

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}

/-- The actual current carrier inherits relative matching from the
    earlier prefix mark, even for arrows collapsing carrier cubes. -/
theorem carrierPreserves : Preserves (P := P) (native P.paths).endpoint :=
  fun f marked => ⟨SignatureNativeDisplayMatchingCoverage.nativeUniform f marked⟩

/-- The exact original computed classifier at a carrier index gives
    the relative matching property on the returned checked operand. -/
theorem carrierOperand_preserves (found : CodeRead host site written) :
    Preserves (P := P) (certify found).1.tree.evaluate.endpoint :=
  (certify_endpoint found).symm ▸
    reindex_preserves (native P.paths).endpoint found.index carrierPreserves

/-- The semantic known branch of the actual returned operand uses
    the original relative matching property. -/
theorem carrierOperand_certificate (found : CodeRead host site written) :
    SignatureNativeCheckedEndpointMatchingUniform.Certificate (certify found).1.tree :=
  carrierOperand_preserves found

variable (factor : Factor host site written)

/-- Test a previous matching map only on the requests selected by the
    actual evaluated argument. There is no modelwise premise on the
    discarded part of the previous display. -/
abbrev SelectedMatching {X Y : P.models.Obj} (f : P.models.Hom X Y) :=
  UniformFillers (over := (matchingMap (interpretedArrow factor.entry f)).pullbackProjection
    (request factor.entry factor.evaluation f)) Cofibrations.original

/-- The literal relative matching chart identifies the actual new
    endpoint matching with the original request at the selected probe. -/
def factorMatching {X Y : P.models.Obj} (f : P.models.Hom X Y) (localFill : SelectedMatching factor f) :
    OriginalMatching factor.checkedOperand.1.tree.evaluate.endpoint f := by
  let e := matchingIso factor.entry factor.evaluation f
  let selected := (matchingMap (interpretedArrow factor.entry f)).pullbackProjection
    (request factor.entry factor.evaluation f)
  let named := reindex factor.entry factor.evaluation
  have localNamed : OriginalMatching named f :=
    UniformFillers.retract (larger := selected) {
      intoDomain := e.forward
      backDomain := e.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare point :=
        (congrArg (fun m => m.apply (e.backward.apply point)) (matchingIso_over factor.entry factor.evaluation f)).symm.trans
          (congrArg selected.apply (e.forward_backward point))
      domainCancel := e.backward_forward
      baseCancel _ := rfl } localFill
  exact factor.checkedOperand_endpoint.symm ▸ localNamed

/-- A global earlier matching lift restricts to the selected requests,
    including for any unmarked terminal arrow supplied separately. -/
def restrictEarlierMatching {X Y : P.models.Obj} (f : P.models.Hom X Y)
    (earlier : OriginalMatching factor.entry f) : SelectedMatching factor f :=
  earlier.pullback (request factor.entry factor.evaluation f)

theorem factorPreserves (previous : Preserves (P := P) factor.entry) :
    Preserves (P := P) factor.checkedOperand.1.tree.evaluate.endpoint :=
  factor.checkedOperand_endpoint.symm ▸ reindex_preserves factor.entry factor.evaluation previous

theorem factorCertificate (previous : Preserves (P := P) factor.entry) :
    SignatureNativeCheckedEndpointMatchingUniform.Certificate factor.checkedOperand.1.tree :=
  factorPreserves factor previous

theorem factorPreservesSelected
    (previous : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      Nonempty (SelectedMatching factor f)) :
    Preserves (P := P) factor.checkedOperand.1.tree.evaluate.endpoint :=
  fun f mark => ⟨factorMatching factor f (Classical.choice (previous f mark))⟩

theorem factorTerminal (localFill : ∀ X, Nonempty (SelectedMatching factor (P.terminal.arrow X))) :
    TerminalMatching factor.checkedOperand.1.tree.evaluate.endpoint :=
  fun X => ⟨factorMatching factor (P.terminal.arrow X) (Classical.choice (localFill X))⟩

theorem factorModelwise_iff :
    TerminalMatching factor.checkedOperand.1.tree.evaluate.endpoint ↔
      Modelwise (P := P) factor.checkedOperand.1.tree.evaluate.endpoint :=
  terminalMatching_iff _ factor.checkedOperand.2.terminal

end Factors

section Lines

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {first last : RawTerm}
  (lower : Operand host site first) (upper : Operand host site last)

private def lineTerminal (side : Bool) :
    SingletonAlong (((line lower upper).ends side).family P.terminal.obj).family.projection
      (Map.identityMap (site.input.space P.terminal.obj)) := by
  cases side
  · exact lower.2.terminal
  · exact upper.2.terminal

/-- Admit the original checked line using only the original marked
    comparisons and the two selected terminal matching criteria. -/
def namedOfTerminal (start : P.models.Obj)
    (lowerRelative : Preserves (P := P) lower.1.tree.evaluate.endpoint)
    (upperRelative : Preserves (P := P) upper.1.tree.evaluate.endpoint)
    (lowerTerminal : TerminalMatching lower.1.tree.evaluate.endpoint)
    (upperTerminal : TerminalMatching upper.1.tree.evaluate.endpoint) :
    Admission start (head lower upper) :=
  .uniform (fun X side => by
    cases side
    · exact Classical.choice (((terminalMatching_iff _ (lineTerminal lower upper false)).mp lowerTerminal) X)
    · exact Classical.choice (((terminalMatching_iff _ (lineTerminal lower upper true)).mp upperTerminal) X))
    (fun side => by
      cases side
      · exact lowerRelative
      · exact upperRelative)

/-- A computed named line uses original matching lifts and needs
    absolute target filling only at one end of each actual line. -/
def namedOfReachable (start : P.models.Obj)
    (source : ∀ side, SignatureNativeReachableCodeLineInitiality.Fill (ends := (line lower upper).ends) start side)
    (lowerRelative : Preserves (P := P) lower.1.tree.evaluate.endpoint)
    (upperRelative : Preserves (P := P) upper.1.tree.evaluate.endpoint)
    (targets : ∀ target : SignatureNativePrefixCodeLineModels.Model (line lower upper).ends,
      Nonempty (SignatureNativeReachableCodeLineInitiality.Fill (ends := (line lower upper).ends) target.old false)) :
    Admission start (head lower upper) :=
  .reachable source (fun side => by
    cases side
    · exact lowerRelative
    · exact upperRelative) targets

/-- A carrier-index read needs no supplied relative coincidence test:
    the computed code and the original carrier use the same marked lifts. -/
def carrierLine (lower : CodeRead host site first) (upper : CodeRead host site last) (start : P.models.Obj)
    (lowerTerminal : TerminalMatching (certify lower).1.tree.evaluate.endpoint)
    (upperTerminal : TerminalMatching (certify upper).1.tree.evaluate.endpoint) :
    Admission start (head (certify lower) (certify upper)) :=
  namedOfTerminal (certify lower) (certify upper) start
    (carrierOperand_preserves lower) (carrierOperand_preserves upper) lowerTerminal upperTerminal

theorem carrierVacant (read : CodeRead host site first) (X : P.models.Obj)
    (vacant : ∀ (arg : (site.input.space X).At 0)
      (value : ((native P.paths).endpoint.family X).family.total.At 0),
      ((native P.paths).endpoint.family X).family.projection.apply value = (read.index.map X).apply arg → False)
    {d : Nat} (value : ((certify read).1.tree.evaluate.endpoint.family X).family.total.At d) : False := by
  apply noCube_of_noVertex (A := ((certify read).1.tree.evaluate.endpoint.family X).family.total) _ value
  rw [certify_endpoint]
  intro point
  let old := ((native P.paths).endpoint.family X).family.reindexFamilyMap (read.index.map X)
  exact vacant point.1 (old.value.apply point) (old.over point)

/-- Even a computed classifier at a single actual earlier index needs
    only vacancy at that index to contribute an empty signed endpoint. -/
def carrierLineVacant (lower : CodeRead host site first) (upper : CodeRead host site last) (start : P.models.Obj)
    (vacant : ((native P.paths).endpoint.family start).family.total.At 0 → False) :
    Admission start (head (certify lower) (certify upper)) :=
  .empty (fun side _ value => by
    cases side
    · exact carrierVacant lower start (fun _ old _ => vacant old) value
    · exact carrierVacant upper start (fun _ old _ => vacant old) value)

/-- Match the original computed code line on its actual selected
    earlier arguments, including the requests at its terminal model. -/
def factorLine (lower : Factor host site first) (upper : Factor host site last) (start : P.models.Obj)
    (lowerMarked : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      Nonempty (SelectedMatching lower f))
    (upperMarked : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      Nonempty (SelectedMatching upper f))
    (lowerTerminal : ∀ X, Nonempty (SelectedMatching lower (P.terminal.arrow X)))
    (upperTerminal : ∀ X, Nonempty (SelectedMatching upper (P.terminal.arrow X))) :
    Admission start (head lower.checkedOperand upper.checkedOperand) :=
  namedOfTerminal lower.checkedOperand upper.checkedOperand start
    (factorPreservesSelected lower lowerMarked) (factorPreservesSelected upper upperMarked)
    (factorTerminal lower lowerTerminal) (factorTerminal upper upperTerminal)

/-- Only the previous fibres over the arguments actually selected in the
    reached prefix need to be empty. -/
abbrev VacantAtArguments {written : RawTerm} (factor : Factor host site written) (X : P.models.Obj) :=
  ∀ (arg : (site.input.space X).At 0) (value : (factor.entry.family X).family.total.At 0),
    (factor.entry.family X).family.projection.apply value = (factor.evaluation.map X).apply arg → False

theorem vacantOperand {written : RawTerm} (factor : Factor host site written) (X : P.models.Obj)
    (vacant : VacantAtArguments factor X) {d : Nat}
    (value : (factor.checkedOperand.1.tree.evaluate.endpoint.family X).family.total.At d) : False := by
  apply noCube_of_noVertex (A := (factor.checkedOperand.1.tree.evaluate.endpoint.family X).family.total) _ value
  rw [factor.checkedOperand_endpoint]
  intro point
  let old := (factor.entry.family X).family.reindexFamilyMap (factor.evaluation.map X)
  exact vacant point.1 (old.value.apply point) (old.over point)

/-- An actual reached prefix where both selected endpoint totals are
    vacant installs the checked code line by the original empty roofs. -/
def factorLineVacant (lower : Factor host site first) (upper : Factor host site last) (start : P.models.Obj)
    (lowerVacant : VacantAtArguments lower start) (upperVacant : VacantAtArguments upper start) :
    Admission start (head lower.checkedOperand upper.checkedOperand) :=
  .empty (fun side _ value => by
    cases side
    · exact vacantOperand lower start lowerVacant value
    · exact vacantOperand upper start upperVacant value)

/-- Produce the actual new model with its original marked outgoing
    roof contractions. -/
def installNamed (prior : Model P) (admitted : Admission prior.object (head lower upper)) :
    Model (line lower upper).next :=
  installHead (head lower upper) prior admitted

theorem installNamed_old (prior : Model P) (admitted : Admission prior.object (head lower upper)) :
    (installNamed lower upper prior admitted).object.old = prior.object :=
  installHead_retains (head lower upper) prior admitted

end Lines

end
end NatCubical.Glue.Sections.SignatureNativeComputedEndpointRoofAdmission
