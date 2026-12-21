import CubicalSignatureMixedParametricInitiality
import CubicalSignatureMixedDependentChoices
import CubicalSignatureWrittenLargeBoundaries

namespace NatCubical.Glue.Sections.SignatureMixedChoiceInitiality

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawTerm)
open SignatureKaposiKovacsLargeGuardedFields (History)
open SignatureMixedHistoryGuards (projection LargeSite largeAt)
open SignatureMixedDependentChoices (Choices)
open SignatureMixedParametricInitiality (Frame Seeds Targets Comparison naturalComparison comparison_unique)
open SignatureCompleteSignature (TypeHost)
open SignatureLexicalTypeClosure (TypeAt)
open SignatureWrittenLargeBoundaries (SelectedIdentity acceptedRecipe readAcceptedSigned readAcceptedSigned_iff IdentityTerminal)
open SignatureKaposiKovacsExternalAtlas (readChoice)

universe u v m w

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {native : Host.{u}} {TermSyntax : Type w} {lexical : TypeHost.{u,w} TermSyntax} {translate : RawTerm → TermSyntax}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq

variable {scope finish : Scope.{u}} {original terminal : Stage} {written : RawSignature}
  (history : History.{u,v,m,w} native lexical translate scope original written finish terminal)

def parameter (frame : Frame finish) : Map frame.scope.total scope.total := frame.chart.thenMap (projection history)

theorem parameter_arrow {before after : Frame finish} (arrow : Frame.Arrow before after) :
    arrow.map.thenMap (parameter history after) = parameter history before :=
  Map.equal_of_apply_eq fun point => congrArg (projection history).apply
    (congrArg (fun name => name.apply point) arrow.same)

/-- Recover the actual dependent field choices represented by a native frame. -/
def fields (frame : Frame finish) : Choices history (parameter history frame) :=
  Choices.disassemble history ⟨frame.chart, rfl⟩

theorem fields_chart (frame : Frame finish) : (Choices.assemble history (fields history frame)).val = frame.chart :=
  congrArg Subtype.val (Choices.assemble_disassemble history ⟨frame.chart, rfl⟩)

/-- The chart square is equivalent to preservation of all these original graph choices,
    including the later choices over the earlier field's changed lift. -/
theorem fields_natural {before after : Frame finish} (arrow : Frame.Arrow before after) :
    (show Choices history (parameter history before) from
      parameter_arrow history arrow ▸ Choices.pull history (fields history after) arrow.map) = fields history before := by
  apply (Choices.pull_eq_iff history (fields history after) (fields history before) arrow.map
    (parameter_arrow history arrow)).mpr
  exact (fields_chart history before).trans (arrow.same.symm.trans
    (congrArg arrow.map.thenMap (fields_chart history after)).symm)

section Signed

def largeBase (site : LargeSite.{u,v} native finish) (frame : Frame finish) : Map frame.scope.total site.scope.base :=
  (frame.chart.thenMap site.suffix).thenMap
    ((TypeAt.here site.accepted.formed).atCurrent.projection.thenMap site.scope.parameters)

theorem largeBase_arrow (site : LargeSite.{u,v} native finish) {before after : Frame finish}
    (arrow : Frame.Arrow before after) : arrow.map.thenMap (largeBase site after) = largeBase site before :=
  Map.equal_of_apply_eq fun point => congrArg
    (((TypeAt.here site.accepted.formed).atCurrent.projection).thenMap site.scope.parameters).apply
    (congrArg (fun name => name.apply point) (Frame.arrow_preserves site arrow))

structure SignedAt (frame : Frame finish) (index : Fin written.length) (tokens : List Nat) where
  site : LargeSite.{u,v} native finish
  original : largeAt history index = some site
  signed : SelectedIdentity.{u,m}
    (acceptedRecipe native site.scope site.written site.accepted) (largeBase site frame) tokens

/-- Generate the original signed tests at an actual large field selected by history ordinal and
    external tags, using the native chart factored through the original recorded prefix. -/
def signedAt (frame : Frame finish) (index : Fin written.length) (tokens : List Nat) :
    Option (SignedAt history frame index tokens) :=
  (largeAt history index).attach.bind fun site =>
    (readAcceptedSigned.{u,m,v} native site.val.scope site.val.written site.val.accepted (largeBase site.val frame) tokens).map
      fun signed => ⟨site.val, site.property, signed⟩

theorem signedAt_presence (frame : Frame finish) (index : Fin written.length) (tokens : List Nat) :
    (signedAt history frame index tokens).isSome ↔
      ∃ site : LargeSite.{u,v} native finish, largeAt history index = some site ∧ IdentityTerminal site.written ∧
        (readChoice.{u,m} (acceptedRecipe native site.scope site.written site.accepted) (largeBase site frame) tokens).isSome := by
  constructor
  · intro present
    obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨site, _, matched⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨signed, read, _⟩ := Option.map_eq_some_iff.mp matched
    exact ⟨site.val, site.property, (readAcceptedSigned_iff native site.val.scope site.val.written site.val.accepted _ _).mp
      (Option.isSome_of_eq_some read)⟩
  · rintro ⟨site, found, identity, read⟩
    have present := (readAcceptedSigned_iff native site.scope site.written site.accepted (largeBase site frame) tokens).mpr
      ⟨identity, read⟩
    obtain ⟨signed, checked⟩ := Option.isSome_iff_exists.mp present
    unfold signedAt
    rw [Option.attach_eq_some _ ⟨site, found⟩, Option.bind_some, checked]
    rfl

end Signed

variable (seed : Seeds original finish) (target : Targets history.ordinaryChain seed)

/-- A family of strict mixed comparisons records the dependent native choices, their actual
    charts, and the row comparisons over those frames. -/
structure JointComparison where
  records : ∀ frame : Frame finish, Choices history (parameter history frame)
  charts : ∀ frame, (Choices.assemble history (records frame)).val = frame.chart
  natural : ∀ {before after : Frame finish} (arrow : Frame.Arrow before after),
    (show Choices history (parameter history before) from
      parameter_arrow history arrow ▸ Choices.pull history (records after) arrow.map) = records before
  ordinary : Comparison history.ordinaryChain seed target

def joint : JointComparison history seed target :=
  ⟨fields history, fields_chart history, fields_natural history, naturalComparison history.ordinaryChain seed target⟩

/-- With fixed parameter charts, the actual mixed records and the natural seed extensions
    determine the joint comparison uniquely. -/
theorem joint_unique (other : JointComparison history seed target) : other = joint history seed target := by
  obtain ⟨records, charts, coherent, rows⟩ := other
  have exactRecords : records = fields history := by
    funext frame
    apply Choices.assemble_injective history
    apply Subtype.ext
    exact (charts frame).trans (fields_chart history frame).symm
  have exactRows : rows = naturalComparison history.ordinaryChain seed target := comparison_unique history.ordinaryChain seed target rows
  cases exactRecords
  cases exactRows
  rfl

section ActualCompiler

variable (policy : SignatureMixedGuardCompiler.Policy.{u,v,m,w} native lexical translate)
  (accepted : (SignatureMixedGuardCompiler.compile policy written scope original).isSome)

set_option hygiene false in
local notation "History" => ((SignatureMixedGuardCompiler.compile policy written scope original).get accepted).history

/-- Apply the joint universal property to the literal history returned by the mixed compiler. -/
theorem compiled_initial
    (seeds : Seeds original ((SignatureMixedGuardCompiler.compile policy written scope original).get accepted).finish)
    (targets : Targets (History).ordinaryChain seeds) :
    ∃ comparison : JointComparison (History) seeds targets,
      ∀ other : JointComparison (History) seeds targets, other = comparison :=
  ⟨joint (History) seeds targets, joint_unique (History) seeds targets⟩

end ActualCompiler

end
end NatCubical.Glue.Sections.SignatureMixedChoiceInitiality
