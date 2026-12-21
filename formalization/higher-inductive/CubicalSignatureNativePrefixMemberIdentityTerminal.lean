import CubicalSignatureNativePrefixMemberIdentitySemantics
import CubicalSignatureNativePrefixGuardedEndpointSource
import CubicalSignatureNativePrefixMemberIdentityPathNames
import CubicalSignatureNativePrefixMemberIdentityPullbacks

namespace NatCubical.Glue.Sections.SignatureNativePrefixMemberIdentityTerminal

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixDisplayPresentation (Presentation)
open SignatureNativePrefixMemberIdentitySemantics (family presentation proofLine)
open SignatureNativePrefixGuardedEndpoints (Rule TerminalFibres)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixMemberIdentitySemantics
  (SelectedMember evaluated evaluatedProjection evaluatedIdentity members members_at meaning meaning_endpoint)


universe u x y

noncomputable section

variable {A E I : Context.{u}}

/-- Each demanded fibre contains at most one cube, at all actual probes. -/
def ThinAlong (over : Map E I) (demand : Map A I) : Prop :=
  ∀ {d : Nat} (point : A.At d) {first next : E.At d},
    over.apply first = demand.apply point →
    over.apply next = demand.apply point → first = next

/-- Identity formation only needs uniqueness at weakened demanded
    indices, with the extra coordinate reserved for the proof. -/
def WeakenedThinAlong (over : Map E I) (demand : Map A I) : Prop :=
  ∀ {d : Nat} (point : A.At d) {first next : E.At (d+1)},
    over.apply first = I.restrict (demand.apply point) CubeSub.weaken →
    over.apply next = I.restrict (demand.apply point) CubeSub.weaken → first = next

theorem ThinAlong.weakened {over : Map E I} {demand : Map A I}
    (thin : ThinAlong over demand) : WeakenedThinAlong over demand := by
  intro d point first next fitsFirst fitsNext
  exact thin _ (fitsFirst.trans (demand.natural point CubeSub.weaken))
    (fitsNext.trans (demand.natural point CubeSub.weaken))

structure SingletonAlong (over : Map E I) (demand : Map A I) where
  chosen : ∀ {d : Nat} (point : A.At d), {value : E.At d // over.apply value = demand.apply point}
  thin : ThinAlong over demand

namespace SingletonAlong

variable {over : Map E I} {demand : Map A I} (fibre : SingletonAlong over demand)

/-- The chosen cubes assemble to a strict natural section over the
    demanded indices because both restrictions have the same projection. -/
def sectionMap : Map A E where
  apply point := (fibre.chosen point).val
  natural point sub := fibre.thin (A.restrict point sub)
    ((over.natural _ sub).symm.trans
      ((congrArg (fun named => I.restrict named sub) (fibre.chosen point).property).trans
        (demand.natural point sub)))
      (fibre.chosen (A.restrict point sub)).property

theorem section_over : fibre.sectionMap.thenMap over = demand :=
  Map.equal_of_apply_eq fun point => (fibre.chosen point).property

end SingletonAlong

section Relative

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S T J : Shape P} {over : Morphism T J} (display : Presentation over)
  (index : Morphism S J) (ends : Bool → Morphism S T) (typed : ∀ side, (ends side).thenMap over = index)
  (X : C.Obj)

private abbrev compact := family display index ends typed X
private abbrev presented := presentation display index ends typed

/-- The compact path is determined by its original parameter and its
    complete native proof line. -/
theorem path_ext {d : Nat} {first next : (compact display index ends typed X).family.total.At d}
    (sameParameter : (compact display index ends typed X).family.projection.apply first =
      (compact display index ends typed X).family.projection.apply next)
    (sameLine : (proofLine display index ends typed X).apply first =
      (proofLine display index ends typed X).apply next) : first = next := by
  let chosen := presented display index ends typed
  let read := chosen.read X
  have probes : read.forward.apply first = read.forward.apply next := by
    apply Subtype.ext
    refine Prod.ext ?_ sameLine
    exact (congrArg (fun move => move.apply first) (chosen.over X)).trans
      (sameParameter.trans (congrArg (fun move => move.apply next) (chosen.over X)).symm)
  exact (read.backward_forward first).symm.trans
    ((congrArg read.backward.apply probes).trans (read.backward_forward next))

variable (demand : Map A (S.space X))

/-- The result identity is thin whenever the operand has at most one
    cube over each weakened demanded index. -/
theorem path_thin
    (thin : WeakenedThinAlong (over.map X) (demand.thenMap (index.map X))) :
    ThinAlong (compact display index ends typed X).family.projection demand := by
  intro d point first next fitsFirst fitsNext
  apply path_ext display index ends typed X (fitsFirst.trans fitsNext.symm)
  apply thin point
  · exact (congrArg (fun move => move.apply first)
      (SignatureNativePrefixMemberIdentitySemantics.proofLine_projects display index ends typed X)).trans
      (congrArg (fun named => (J.space X).restrict ((index.map X).apply named) CubeSub.weaken) fitsFirst)
  · exact (congrArg (fun move => move.apply next)
      (SignatureNativePrefixMemberIdentitySemantics.proofLine_projects display index ends typed X)).trans
      (congrArg (fun named => (J.space X).restrict ((index.map X).apply named) CubeSub.weaken) fitsNext)

private abbrev weakEnd {d : Nat} (point : A.At d) (side : Bool) :=
  (T.space X).restrict (((ends side).map X).apply (demand.apply point)) CubeSub.weaken

include typed in
private theorem weakEnd_over {d : Nat} (point : A.At d) (side : Bool) :
    (over.map X).apply (weakEnd ends X demand point side) =
      (J.space X).restrict ((index.map X).apply (demand.apply point)) CubeSub.weaken :=
  ((over.map X).natural _ CubeSub.weaken).symm.trans
    (congrArg (fun base => (J.space X).restrict base CubeSub.weaken)
      (congrArg (fun move : Morphism S J => (move.map X).apply (demand.apply point)) (typed side)))

private def chosenProofInput
    (thin : WeakenedThinAlong (over.map X) (demand.thenMap (index.map X))) {d : Nat} (point : A.At d) :
    SignatureNativePrefixIdentityInputs.Input over index ends X d where
  parameter := demand.apply point
  line := weakEnd ends X demand point false
  projects := weakEnd_over index ends typed X demand point false
  endpoint side :=
    (congrArg (fun line => (T.space X).restrict line (CubeSub.close side))
      (thin point (weakEnd_over index ends typed X demand point false) (weakEnd_over index ends typed X demand point side))).trans
      (restrict_weaken_close (T.space X) (((ends side).map X).apply (demand.apply point)) side)

private abbrev request
    (thin : WeakenedThinAlong (over.map X) (demand.thenMap (index.map X))) {d : Nat} (point : A.At d) :=
  ((SignatureNativePrefixRelativeIdentityRequests.into over index ends typed).map X).apply
    (SignatureNativePrefixIdentityInputs.write over index ends (chosenProofInput index ends typed X demand thin point))

/-- The canonical inhabitant is the actual degenerate path at the first
    endpoint. At most one operand cube over each weakened probe ensures
    that this same path reaches the second endpoint. -/
def pathSingleton (thin : WeakenedThinAlong (over.map X) (demand.thenMap (index.map X))) :
    SingletonAlong (compact display index ends typed X).family.projection demand where
  chosen point := ⟨((presented display index ends typed).read X).backward.apply (request index ends typed X demand thin point), by
    let chosen := presented display index ends typed
    let read := chosen.read X
    let raw := request index ends typed X demand thin point
    exact (congrArg (fun move => move.apply (read.backward.apply raw)) (chosen.over X)).symm.trans
      (congrArg ((SignatureNativePrefixMemberIdentitySemantics.parameter over index ends typed).map X).apply
        (read.forward_backward raw))⟩
  thin := path_thin display index ends typed X demand thin

theorem pathSingleton_whole
    (thin : WeakenedThinAlong (over.map X) (demand.thenMap (index.map X))) {d : Nat} (point : A.At d) :
    (proofLine display index ends typed X).apply ((pathSingleton display index ends typed X demand thin).chosen point).val =
      weakEnd ends X demand point false := by
  let chosen := presented display index ends typed
  let raw := request index ends typed X demand thin point
  exact congrArg ((SignatureNativePrefixMemberIdentitySemantics.whole over index ends typed).map X).apply
    ((chosen.read X).forward_backward raw)

theorem pathSingleton_section_whole
    (thin : WeakenedThinAlong (over.map X) (demand.thenMap (index.map X))) :
    (pathSingleton display index ends typed X demand thin).sectionMap.thenMap (proofLine display index ends typed X) =
      (demand.thenMap ((ends false).map X)).thenMap (BrownMappingPaths.constant (T.space X)) :=
  Map.equal_of_apply_eq (pathSingleton_whole display index ends typed X demand thin)

end Relative

section Guard

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {entry : Endpoint S} {motion : Motions entry} (rule : Rule entry motion) (X : C.Obj)

/-- A singleton on the exact result map suffices for the guarded terminal,
    including on previously specified boundary values. -/
def toTerminalFibres (fibre : SingletonAlong (entry.family X).family.projection (rule.result.map X)) :
    TerminalFibres rule X where
  chosen := fibre.chosen
  unique point _ fits := fibre.thin point fits (fibre.chosen point).property

theorem terminalThin (fibres : TerminalFibres rule X) :
    ThinAlong (entry.family X).family.projection (rule.result.map X) := by
  intro d point first next fitsFirst fitsNext
  exact fibres.same point fitsFirst fitsNext

/-- Use the already accepted operand's terminal data at a different
    input when the demanded indices factor through its actual inputs. -/
theorem terminalThin_factor (fibres : TerminalFibres rule X) (demand : Map A (S.space X))
    (through : Map A (rule.input.space X)) (reads : through.thenMap (rule.result.map X) = demand) :
    ThinAlong (entry.family X).family.projection demand := by
  intro d point first next fitsFirst fitsNext
  let selected := through.apply point
  have selectedReads := congrArg (fun move => move.apply point) reads
  exact fibres.same selected (fitsFirst.trans selectedReads.symm) (fitsNext.trans selectedReads.symm)

end Guard

section Lexical

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} {host : Host.{u}} {site : Site P scope}
  {written first last : RawTerm} (code : Meaning host site written) (motion : Motions code.endpoint)
  (a : SelectedMember code motion first) (b : SelectedMember code motion last) (X : C.Obj)

def lexicalSingleton (demand : Map A (site.input.space X))
    (thin : ThinAlong (code.endpoint.family X).family.projection demand) :
    SingletonAlong ((meaning code motion a b).endpoint.family X).family.projection demand := by
  have base : SingletonAlong ((evaluatedIdentity code motion a b).family X).family.projection demand :=
    pathSingleton (evaluated code motion) (Morphism.id site.input) (members code motion a b) (members_at code motion a b)
      X demand thin.weakened
  exact (meaning_endpoint code motion a b).symm ▸ base

variable {outputMotion : Motions (meaning code motion a b).endpoint}
  (result : Rule (meaning code motion a b).endpoint outputMotion)

/-- This is the actual terminal-fibre argument of the guarded compiler
    for a checked member-identity output. -/
def lexicalTerminalFibres
    (thin : ThinAlong (code.endpoint.family X).family.projection (result.result.map X)) :
    TerminalFibres result X :=
  toTerminalFibres result X (lexicalSingleton code motion a b X (result.result.map X) thin)

end Lexical

section Declaration

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixMemberIdentityPathNames (meaningPaths)
open SignatureNativePrefixMemberIdentityPullbacks (lexicalMeaningEndpointSupport)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration next)

variable {B : Context.{u}} {old : Prefix B}
  {scope : Scope.{u}} {host : Host.{u}} {site : Site old.paths scope}
  {written first last : RawTerm} (code : Meaning host site written) (motion : Motions code.endpoint)
  (a : SelectedMember code motion first) (b : SelectedMember code motion last)
  (operandNames : Naming code.endpoint motion)

variable (boundary : Boundary (meaning code motion a b) (meaningPaths code motion a b operandNames).1)
  (operandSupport : EndpointSupport old code.endpoint)
  (thin : ThinAlong (code.endpoint.family old.terminal.obj).family.projection
    (Map.identityMap (site.input.space old.terminal.obj)))

/-- Assemble the guarded declaration directly at the checked identity
    output. Only the written boundary and the operand's previously
    interpreted laws are inputs. -/
def declaration : Declaration (meaning code motion a b) (meaningPaths code motion a b operandNames).1 boundary where
  naming := (meaningPaths code motion a b operandNames).2
  fibres := lexicalTerminalFibres code motion a b old.terminal.obj boundary.rule thin
  support := lexicalMeaningEndpointSupport code motion a b (old.generated_supported site.generated) operandSupport

/-- Install the actual selected path constructor over the earlier prefix. -/
abbrev installed : Prefix B :=
  next (declaration code motion a b operandNames boundary operandSupport thin)

/-- Reuse an earlier guarded terminal at exactly the indices encountered
    by the identity declaration at the earlier terminal object. -/
def declarationOfEarlierTerminal {earlier : Rule code.endpoint motion}
    (accepted : TerminalFibres earlier old.terminal.obj)
    (through : Map (site.input.space old.terminal.obj) (earlier.input.space old.terminal.obj))
    (reads : through.thenMap (earlier.result.map old.terminal.obj) = Map.identityMap _) :
    Declaration (meaning code motion a b) (meaningPaths code motion a b operandNames).1 boundary :=
  declaration code motion a b operandNames boundary operandSupport
    (terminalThin_factor earlier old.terminal.obj accepted (Map.identityMap _) through reads)

end Declaration
end
end NatCubical.Glue.Sections.SignatureNativePrefixMemberIdentityTerminal
