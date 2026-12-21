import CubicalSignatureKaposiKovacsSyntax
import CubicalPresheafPathBaseChange
import CubicalPresheafLineEquivalence

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRules

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler SignatureSurface
open SignatureLargeFormations (Formed)

universe u v w z q

/-! Cubical implementations of the equality cases of the displayed and
section translations in Kaposi–Kovács (2020), §§6 and 8. -/

section PathOver

variable {Γ : Presheaf.{v}} {A : Presheaf.{w}} {B : Presheaf.{z}}
  {projection : Map A B} (line : PathLine Γ projection) (display : Fibrant.{w,q} A)

/-- A displayed endpoint is a value of the predicate at the actual
underlying endpoint, with its original parameter map. -/
structure Endpoints where
  lift : Bool → Map Γ display.family.total
  projects : ∀ {d : Nat} (side : Bool) (parameter : Γ.At d),
    display.family.projection.apply ((lift side).apply parameter) = (line.endpoint side).apply parameter

variable (ends : Endpoints line display)

/-- Over a chosen original proof, a displayed equality is an actual
dependent line above the proof's complete cube, with both lifted ends. -/
def overLine : PathLine line.displayed.total display.family.projection where
  line proof := proof.2.value
  natural _ _ := rfl
  endpoint side := line.displayed.projection.thenMap (ends.lift side)
  endpoint_at side proof := (ends.projects side proof.1).trans (proof.2.endpoint side).symm

def displayedIdentity : Fibrant.{max v w,max w q} line.displayed.total :=
  (overLine line display ends).fibrant display.kan

theorem displayed_signed_endpoint {d : Nat} (proof : line.displayed.total.At d)
    (lift : (overLine line display ends).Member proof) (side : Bool) :
    display.family.total.restrict lift.value (CubeSub.close side) = (ends.lift side).apply proof.1 :=
  lift.endpoint side

theorem displayed_projects_full {d : Nat} (proof : line.displayed.total.At d)
    (lift : (overLine line display ends).Member proof) :
    display.family.projection.apply lift.value = proof.2.value :=
  lift.atLine

/-- A whole section over the underlying type. Its action on terms and
paths uses one strictly natural map. -/
structure Section where
  value : Map A display.family.total
  projects : ∀ {d : Nat} (entry : A.At d), display.family.projection.apply (value.apply entry) = entry

namespace Section

variable {display} (sigma : Section display)

def endpoints : Endpoints line display where
  lift side := (line.endpoint side).thenMap sigma.value
  projects side parameter := sigma.projects ((line.endpoint side).apply parameter)

/-- Apply the actual section to the whole proof. This is the
dependent action of the section on the original path. -/
def liftMember {d : Nat} (proof : line.displayed.total.At d) :
    (overLine line display (sigma.endpoints line)).Member proof where
  value := sigma.value.apply proof.2.value
  atLine := sigma.projects proof.2.value
  endpoint side := (sigma.value.natural proof.2.value (CubeSub.close side)).trans
    (congrArg sigma.value.apply (proof.2.endpoint side))

def liftProof : Map line.displayed.total (displayedIdentity line display (sigma.endpoints line)).family.total where
  apply proof := ⟨proof, sigma.liftMember line proof⟩
  natural proof sub := Sigma.ext rfl (PathLine.Member.heq_value rfl (sigma.value.natural proof.2.value sub.lift))

theorem liftProof_over {d : Nat} (proof : line.displayed.total.At d) :
    ((sigma.liftProof line).apply proof).1 = proof := rfl

theorem liftMember_evaluates {d : Nat} (proof : line.displayed.total.At d) (position : Dimension d) :
    (sigma.liftMember line proof).evaluate position = sigma.value.apply (proof.2.evaluate position) :=
  sigma.value.natural proof.2.value (FibreAxes.specialize position)

/-- For fixed section endpoints the coherence condition compares the
canonical image and the actual displayed proof over exactly the same
base proof. No judgemental equality between the proofs is needed. -/
def coherenceLine :
    PathLine (displayedIdentity line display (sigma.endpoints line)).family.total
      (displayedIdentity line display (sigma.endpoints line)).family.projection where
  line proof := line.displayed.total.restrict proof.1 CubeSub.weaken
  natural proof sub := restrict_weaken_lift line.displayed.total proof.1 sub
  endpoint
    | false => (displayedIdentity line display (sigma.endpoints line)).family.projection.thenMap (sigma.liftProof line)
    | true => Map.identityMap _
  endpoint_at side proof := by
    cases side <;> exact (restrict_weaken_close line.displayed.total proof.1 _).symm

def coherence : Fibrant.{max v w q,max v w q}
    (displayedIdentity line display (sigma.endpoints line)).family.total :=
  (sigma.coherenceLine line).fibrant (displayedIdentity line display (sigma.endpoints line)).kan

/-- When the displayed proof is the image of the section, its section
coherence is the actual degenerate cubical path. -/
def reflexiveCoherence {d : Nat} (proof : line.displayed.total.At d) :
    (sigma.coherenceLine line).Member ((sigma.liftProof line).apply proof) where
  value := (displayedIdentity line display (sigma.endpoints line)).family.total.restrict
    ((sigma.liftProof line).apply proof) CubeSub.weaken
  atLine := rfl
  endpoint side := by
    cases side <;> exact restrict_weaken_close _ _ _

end Section

/-- Parameter substitution of a path and lifts, using the actual path
presheaf map. Sections and their proof values keep both signed ends. -/
def pullPath (proofs : Map Γ line.displayed.total) : PathLine Γ display.family.projection :=
  (overLine line display ends).precompose proofs

theorem pullPath_endpoint (proofs : Map Γ line.displayed.total)
    (actually : ∀ {d : Nat} (parameter : Γ.At d), (proofs.apply parameter).1 = parameter)
    {d : Nat} (parameter : Γ.At d) (side : Bool) :
    ((pullPath line display ends proofs).endpoint side).apply parameter = (ends.lift side).apply parameter :=
  congrArg (ends.lift side).apply (actually parameter)

def displayed_substitution {Δ : Presheaf.{u}} (change : Map Δ line.displayed.total) :
    FibrantIso (((overLine line display ends).precompose change).fibrant display.kan)
      ((displayedIdentity line display ends).reindex change) :=
  (overLine line display ends).precomposeIso change _

namespace Transport

variable {display} {ends : Endpoints line display}

private theorem lowerAt {d : Nat} (proof : line.displayed.total.At d) :
    display.family.projection.apply ((ends.lift false).apply proof.1) =
      A.restrict proof.2.value (CubeSub.close false) :=
  (ends.projects false proof.1).trans (proof.2.endpoint false).symm

/-- Ordinary chosen transport of the displayed lower endpoint along
the entire algebraic proof. -/
def lowerTransport {d : Nat} (proof : line.displayed.total.At d) : display.family.total.At d :=
  display.kan.lineForward proof.2.value ((ends.lift false).apply proof.1) (lowerAt line proof)

theorem lowerTransport_at {d : Nat} (proof : line.displayed.total.At d) :
    display.family.projection.apply (lowerTransport line (ends := ends) proof) = (line.endpoint true).apply proof.1 :=
  (display.kan.lineForward_at proof.2.value ((ends.lift false).apply proof.1) (lowerAt line proof)).trans
    (proof.2.endpoint true)

private def box {d : Nat} (proof : line.displayed.total.At d)
    (lifted : (overLine line display ends).Member proof) : TwoWallBox display.family.projection d where
  line := proof.2.value
  cap := display.family.total.restrict ((ends.lift false).apply proof.1) CubeSub.weaken
  capAt :=
    (display.family.projection.natural _ _).symm.trans
      (congrArg (fun source => A.restrict source CubeSub.weaken) (lowerAt line proof))
  walls side := if side then lifted.value else
    display.kan.lineForwardFill proof.2.value ((ends.lift false).apply proof.1) (lowerAt line proof)
  wallAt side := by
    cases side
    · exact display.kan.lineForwardFill_at _ _ _
    · exact lifted.atLine
  wallLower side := by
    cases side
    · exact (display.kan.lineForwardFill_lower _ _ _).trans (restrict_weaken_close _ _ false).symm
    · exact (lifted.endpoint false).trans (restrict_weaken_close _ _ true).symm

/-- Convert a displayed dependent line to the transport equation used
by the displayed equality rule of the original translation. A two-wall
fill compares the chosen transport line with the actual lift. -/
def comparison {d : Nat} (proof : line.displayed.total.At d)
    (lifted : (overLine line display ends).Member proof) : display.family.total.At (d+1) :=
  display.family.total.restrict ((box line proof lifted).fill display.kan) (CubeSub.close true)

theorem comparison_at {d : Nat} (proof : line.displayed.total.At d)
    (lifted : (overLine line display ends).Member proof) :
    display.family.projection.apply (comparison line proof lifted) =
      A.restrict ((line.endpoint true).apply proof.1) CubeSub.weaken := by
  unfold comparison
  rw [← display.family.projection.natural, TwoWallBox.fill_at, ← Box.end_restrict]
  exact congrArg (fun value => A.restrict value CubeSub.weaken) (proof.2.endpoint true)

theorem comparison_lower {d : Nat} (proof : line.displayed.total.At d)
    (lifted : (overLine line display ends).Member proof) :
    display.family.total.restrict (comparison line proof lifted) (CubeSub.close false) =
      lowerTransport line (ends := ends) proof := by
  unfold comparison
  rw [Box.end_restrict, TwoWallBox.fill_wall]
  exact display.kan.lineForwardFill_upper _ _ _

theorem comparison_upper {d : Nat} (proof : line.displayed.total.At d)
    (lifted : (overLine line display ends).Member proof) :
    display.family.total.restrict (comparison line proof lifted) (CubeSub.close true) =
      (ends.lift true).apply proof.1 := by
  unfold comparison
  rw [Box.end_restrict, TwoWallBox.fill_wall]
  exact lifted.endpoint true

private theorem box_pull {d e : Nat} (proof : line.displayed.total.At d)
    (lifted : (overLine line display ends).Member proof) (sub : CubeSub d e) :
    (box line proof lifted).pull sub =
      box line (line.displayed.total.restrict proof sub) (lifted.restrict sub) := by
  refine TwoWallBox.eq_fields ?_ ?_ ?_
  · rfl
  · change display.family.total.restrict (display.family.total.restrict ((ends.lift false).apply proof.1) CubeSub.weaken)
      sub.lift = display.family.total.restrict ((ends.lift false).apply (Γ.restrict proof.1 sub)) CubeSub.weaken
    rw [restrict_weaken_lift, (ends.lift false).natural]
  · intro side
    cases side
    · have moved := display.kan.lineForwardFill_natural proof.2.value
        ((ends.lift false).apply proof.1) (lowerAt line proof) sub
      have lower := (ends.lift false).natural proof.1 sub
      change display.family.total.restrict
          (display.kan.lineForwardFill proof.2.value ((ends.lift false).apply proof.1) (lowerAt line proof)) sub.lift =
        display.kan.lineForwardFill (A.restrict proof.2.value sub.lift)
          ((ends.lift false).apply (Γ.restrict proof.1 sub)) (lowerAt line (line.displayed.total.restrict proof sub))
      have atNext := lowerAt line (ends := ends) (line.displayed.total.restrict proof sub)
      have atPrior := (congrArg display.family.projection.apply lower).trans atNext
      exact (moved atPrior).trans (display.kan.lineForwardFill_cap_congr _ lower atPrior atNext)
    · rfl

theorem comparison_natural {d e : Nat} (proof : line.displayed.total.At d)
    (lifted : (overLine line display ends).Member proof) (sub : CubeSub d e) :
    display.family.total.restrict (comparison line proof lifted) sub.lift =
      comparison line (line.displayed.total.restrict proof sub) (lifted.restrict sub) := by
  unfold comparison
  rw [Box.end_restrict, TwoWallBox.fill_natural, box_pull]

private theorem forward_congr {d : Nat} (parameter : A.At (d+1))
    {first next : display.family.total.At d}
    (same : first = next)
    (atFirst : display.family.projection.apply first = A.restrict parameter (CubeSub.close false))
    (atNext : display.family.projection.apply next = A.restrict parameter (CubeSub.close false)) :
    display.kan.lineForward parameter first atFirst = display.kan.lineForward parameter next atNext := by
  cases same
  rfl

def transported : Map line.displayed.total display.family.total where
  apply proof := lowerTransport line (ends := ends) proof
  natural proof sub := by
    have lower := (ends.lift false).natural proof.1 sub
    have atNext := lowerAt line (ends := ends) (line.displayed.total.restrict proof sub)
    have atPrior := (congrArg display.family.projection.apply lower).trans atNext
    exact (display.kan.lineForward_natural proof.2.value ((ends.lift false).apply proof.1)
      (lowerAt line proof) sub atPrior).trans (forward_congr _ lower atPrior atNext)

/-- The transported endpoint formula and its chosen Kan display. The
line stays over the upper algebraic endpoint during the comparison. -/
def transportLine : PathLine line.displayed.total display.family.projection where
  line proof := A.restrict ((line.endpoint true).apply proof.1) CubeSub.weaken
  natural proof sub :=
    (restrict_weaken_lift A ((line.endpoint true).apply proof.1) sub).trans
      (congrArg (fun value => A.restrict value CubeSub.weaken) ((line.endpoint true).natural proof.1 sub))
  endpoint
    | false => transported line (ends := ends)
    | true => line.displayed.projection.thenMap (ends.lift true)
  endpoint_at side proof := by
    cases side
    · exact (lowerTransport_at line (ends := ends) proof).trans (restrict_weaken_close A _ false).symm
    · exact (ends.projects true proof.1).trans (restrict_weaken_close A _ true).symm

def transportIdentity : Fibrant.{max v w,max w q} line.displayed.total :=
  (transportLine line (ends := ends)).fibrant display.kan

/-- Interpret the displayed equality in the transport presentation
used by the signature translation. This map preserves the original
proof parameter and recalculates the comparison under substitution. -/
def asTransportEquation :
    Map (displayedIdentity line display ends).family.total (transportIdentity line (ends := ends)).family.total where
  apply witness :=
    ⟨witness.1, ⟨comparison line witness.1 witness.2, comparison_at line witness.1 witness.2,
      fun side => by
        cases side
        · exact comparison_lower line witness.1 witness.2
        · exact comparison_upper line witness.1 witness.2⟩⟩
  natural witness sub := Sigma.ext rfl (PathLine.Member.heq_value rfl
    (comparison_natural line witness.1 witness.2 sub))

end Transport

end PathOver

section Members

variable {Γ : Context.{u}} (identity : MemberIdentity Γ)
  (display : Fibrant.{u+1,q} identity.ambient.family.total)
  (ends : Endpoints identity.line display)

/-- Pull back the dependent equality along the actual small
Russell encoding of the original member identity. -/
def memberDisplay : Fibrant.{u+1,max (u+1) q} identity.family.family.total :=
  (displayedIdentity identity.line display ends).reindex
    (SmallDisplayedPaths.encodeMap identity.ambient identity.line)

def memberProof (written : MemberAt identity.code) : Map Γ identity.line.displayed.total :=
  let decoded : SectionAt identity.family := cast (congrArg SectionAt identity.code_decodes) written
  decoded.term.name.thenMap (SmallDisplayedPaths.encodeMap identity.ambient identity.line)

theorem memberProof_over (written : MemberAt identity.code) {d : Nat} (parameter : Γ.At d) :
    ((memberProof identity written).apply parameter).1 = parameter :=
  (cast (congrArg SectionAt identity.code_decodes) written).atParameter parameter

/-- The concrete displayed method over a checked native small proof. -/
def memberMethod (written : MemberAt identity.code) : Fibrant.{u+1,max (u+1) q} Γ :=
  (pullPath identity.line display ends (memberProof identity written)).fibrant display.kan

end Members

section PredicateFamilies

variable {Γ : Context.{u}} (code : Map Γ russellUniverse.{u})

/-- Predicates on the actual decoded term of a universe code. -/
noncomputable def predicatesFor : Fibrant.{u+1,u+1} Γ :=
  (Russell.decodeFibrant code).pi (Formed.universeFamily (Russell.decodeFibrant code).family.total)

noncomputable abbrev PredicateContext := (predicatesFor code).family.total

noncomputable def predicateArgumentsFor : Fibrant.{u+1,u} (PredicateContext code) :=
  (Russell.decodeFibrant code).reindex (predicatesFor code).family.projection

/-- Decode the small value of a predicate at its actual argument.
The evaluation is natural at every cube restriction. -/
noncomputable def predicateCodeFor : Map (predicateArgumentsFor code).family.total russellUniverse.{u} where
  apply point :=
    let decode := (Russell.decodeFibrant code).family.reindexFamilyMap (predicatesFor code).family.projection
    (DependentProduct.evaluate point.1 (decode.value.apply point) rfl).2
  natural point sub := by
    let decode := (Russell.decodeFibrant code).family.reindexFamilyMap (predicatesFor code).family.projection
    have natural := DependentProduct.evaluate_natural point.1 (decode.value.apply point) rfl sub
      ((Russell.decodeFibrant code).family.projection.natural (decode.value.apply point) sub).symm
    have arguments := decode.value.natural point sub
    have fixed := DependentProduct.evaluate_eq (a := (Russell.decodeFibrant code).family.projection)
      (b := (Formed.universeFamily (Russell.decodeFibrant code).family.total).family.projection)
      (first := (predicatesFor code).family.total.restrict point.1 sub)
      (next := ((predicateArgumentsFor code).family.total.restrict point sub).1) rfl arguments rfl rfl
    exact congrArg Sigma.snd (natural.trans fixed)

/-- The section interpretation of the universe is the dependent
product of the actual decoded values of the selected predicate. -/
noncomputable def sectionsFor : Fibrant.{u+1,u+1} (PredicateContext code) :=
  (predicateArgumentsFor code).pi (Russell.decodeFibrant (predicateCodeFor code))

/-- Abstract a given predicate on actual elements of a decoded code.
Its argument is the original decoded family, with no quotation step. -/
noncomputable def predicateSectionFor
    (predicate : Map (Russell.decodeFibrant code).family.total russellUniverse.{u}) :
    Section (predicatesFor code) :=
  let body : Map (Russell.decodeFibrant code).family.total
      (Formed.universeFamily (Russell.decodeFibrant code).family.total).family.total :=
    ⟨fun arg => ⟨arg, predicate.apply arg⟩, fun arg sub => Sigma.ext rfl (heq_of_eq (predicate.natural arg sub))⟩
  ⟨DependentProduct.abstract body (fun _ => rfl), fun _ => rfl⟩

end PredicateFamilies

section Codes

variable {Γ : Context.{u}} (identity : CodeIdentity Γ)

abbrev CodeCarrier := identity.binder.pointed.total

def universalCode : Map (CodeCarrier identity) russellUniverse.{u} :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

def elements : Fibrant.{u+1,u} (CodeCarrier identity) :=
  Russell.decodeFibrant (universalCode identity)

noncomputable abbrev predicates := predicatesFor (universalCode identity)

noncomputable abbrev PredicateCarrier := (predicates identity).family.total

noncomputable abbrev predicateArguments := predicateArgumentsFor (universalCode identity)

noncomputable abbrev predicateCode := predicateCodeFor (universalCode identity)

noncomputable abbrev sections := sectionsFor (universalCode identity)

variable (displayedEnds : Endpoints identity.line (predicates identity))

/-- Code identities lift to paths of predicates over the original
line of universe codes. -/
noncomputable def codeDisplay : Fibrant.{u+1,u+1} identity.family.total :=
  displayedIdentity identity.line (predicates identity) displayedEnds

/-- A section identity for codes is a dependent path of actual
sections along the given path of predicates. -/
noncomputable def codeSectionDisplay
    (sectionEnds : Endpoints (overLine identity.line (predicates identity) displayedEnds) (sections identity)) :
    Fibrant.{u+1,u+1} (codeDisplay identity displayedEnds).family.total :=
  displayedIdentity (overLine identity.line (predicates identity) displayedEnds) (sections identity) sectionEnds

end Codes

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRules
