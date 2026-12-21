import CubicalSignatureNativePrefixSignedClockSystems
import CubicalSignatureNativePrefixCornerReplay

namespace NatCubical.Glue.Sections.SignatureNativePrefixSignedCornerCharts

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeGuardedCellFilling (faceContext pullFace inclusion)
open SignatureNativePrefixSignedClockSystems (ClockCube clockAt face face_holds insert insert_signed deleteAxis
  insert_omit_on_face omit_insert remainingClocks faces_disjoint)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixTermExpressions (Substitution)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

abbrev Guard (K : Context.{u}) := CofibrantParameterFace Cofibrations.original K

private def meetExtent {d : Nat} (first next : Extent d) : Extent d where
  holds sub := first.holds sub ∧ next.holds sub
  stable onBoth after := ⟨first.stable onBoth.1 after, next.stable onBoth.2 after⟩
  congruent agrees := and_congr (first.congruent agrees) (next.congruent agrees)

private theorem meet_allowed {d : Nat} {first next : Extent d}
    (left : Cofibrations.original.allows first) (right : Cofibrations.original.allows next) :
    Cofibrations.original.allows (meetExtent first next) := by
  obtain ⟨p, rfl⟩ := left
  obtain ⟨q, rfl⟩ := right
  refine ⟨.meet p q, Extent.ext_holds fun sub => ?_⟩
  rw [Extent.formula_holds]
  change ((p.subst sub).erase.holds [] && (q.subst sub).erase.holds []) = true ↔
    (Extent.formula p).holds sub ∧ (Extent.formula q).holds sub
  rw [Extent.formula_holds, Extent.formula_holds, Bool.and_eq_true]

/-- Simultaneous activity is a conjunction of the two original-face
    conditions. It remains in the original CCHM cofibrations. -/
def meet {K : Context.{u}} (first next : Guard K) : Guard K where
  extent value := meetExtent (first.extent value) (next.extent value)
  pull value sub := Extent.ext_holds fun after => by
    change (first.extent value).holds (sub.thenDo after) ∧ (next.extent value).holds (sub.thenDo after) ↔
      (first.extent (K.restrict value sub)).holds after ∧ (next.extent (K.restrict value sub)).holds after
    rw [← first.pull, ← next.pull]
  allows value := meet_allowed (first.allows value) (next.allows value)
  test value sub := @instDecidableAnd _ _ (first.test value sub) (next.test value sub)

theorem meet_holds {K : Context.{u}} (first next : Guard K) {d : Nat} (point : K.At d) :
    (meet first next).Holds point ↔ first.Holds point ∧ next.Holds point := Iff.rfl

section Signed

variable {n : Nat} (first next : Fin (n+1)) (lower upper : Bool)

abbrev both := meet (face.{u} first lower) (face next upper)

abbrev remaining := pullFace (face.{u} next upper) (insert first lower)

/-- Remove one signed coordinate, keeping the second actual condition
    on the clocks that remain. Insertion and deletion are inverse on
    this chart, including when the second condition is empty. -/
def staged : Iso (faceContext (remaining first next lower upper))
    (faceContext (both first next lower upper)) where
  forward := ⟨fun point => ⟨(insert first lower).apply point.val,
    ⟨insert_signed first lower point.val, point.property⟩⟩,
    fun point sub => Subtype.ext ((insert first lower).natural point.val sub)⟩
  backward := ⟨fun point => ⟨(deleteAxis first).apply point.val, by
    change (face next upper).Holds ((insert first lower).apply ((deleteAxis first).apply point.val))
    rw [insert_omit_on_face first lower point.val point.property.1]
    exact point.property.2⟩, fun point sub => Subtype.ext ((deleteAxis first).natural point.val sub)⟩
  backward_forward point := Subtype.ext (congrArg (fun map => map.apply point.val) (omit_insert first lower))
  forward_backward point := Subtype.ext (insert_omit_on_face first lower point.val point.property.1)

theorem staged_coordinates : (staged first next lower upper).forward.thenMap (inclusion (both first next lower upper)) =
    (inclusion (remaining first next lower upper)).thenMap (insert first lower) := rfl

/-- Equal signed conditions insert their coordinate without imposing
    any further condition on the remaining clocks. -/
def sameFace : Iso (ClockCube.{u} n) (faceContext (both first first lower lower)) where
  forward := ⟨fun point => ⟨(insert first lower).apply point,
    ⟨insert_signed first lower point, insert_signed first lower point⟩⟩,
    fun point sub => Subtype.ext ((insert first lower).natural point sub)⟩
  backward := (inclusion (both first first lower lower)).thenMap (deleteAxis first)
  backward_forward point := congrArg (fun map => map.apply point) (omit_insert first lower)
  forward_backward point := Subtype.ext (insert_omit_on_face first lower point.val point.property.1)

theorem opposite_empty {d : Nat} (point : (faceContext (both first first false true)).At d) : False :=
  faces_disjoint first point.val point.property.1 point.property.2

/-- Renumber a surviving coordinate after deleting the first one. -/
def survivingAxis (distinct : next ≠ first) : Fin n :=
  if before : next.val < first.val then ⟨next.val, by omega⟩ else ⟨next.val - 1, by
    have apart : next.val ≠ first.val := fun equal => distinct (Fin.ext equal)
    omega⟩

theorem surviving_clock (distinct : next ≠ first) :
    (insert first lower : Map (ClockCube.{u} n) _).thenMap (clockAt next) =
      clockAt (survivingAxis first next distinct) := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point with ⟨point⟩
  induction point using Quot.ind with
  | mk raw =>
    change (⟨Quot.mk _ (fun _ : Fin 1 =>
      ((if equal : next = first then (if lower then .top else .bottom)
        else .literal (survivingAxis first next equal) true : Dimension n).subst raw))⟩ :
      SignatureNativePathInputRule.Clock.{u}.At d) =
        ⟨Quot.mk _ (fun _ : Fin 1 => raw (survivingAxis first next distinct))⟩
    rw [dite_eq_right distinct]
    rfl

private theorem remaining_holds (distinct : next ≠ first) {d : Nat} (point : (ClockCube.{u} n).At d) :
    (remaining first next lower upper).Holds point ↔ (face (survivingAxis first next distinct) upper).Holds point := by
  change (face next upper).Holds ((insert first lower).apply point) ↔
    (face (survivingAxis first next distinct) upper).Holds point
  rw [face_holds, face_holds]
  exact Iff.of_eq (congrArg (fun map => (map.apply point).down = RelativeMapHomotopy.endPosition upper)
    (surviving_clock first next lower distinct))

private def survivingFace (distinct : next ≠ first) :
    Iso (faceContext (face.{u} (survivingAxis first next distinct) upper))
      (faceContext (remaining first next lower upper)) where
  forward := ⟨fun point => ⟨point.val, (remaining_holds first next lower upper distinct point.val).mpr point.property⟩,
    fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨point.val, (remaining_holds first next lower upper distinct point.val).mp point.property⟩,
    fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

end Signed

private def composeIso {A D E : Context.{u}} (first : Iso A D) (next : Iso D E) : Iso A E where
  forward := first.forward.thenMap next.forward
  backward := next.backward.thenMap first.backward
  backward_forward point := (congrArg first.backward.apply (next.backward_forward (first.forward.apply point))).trans
    (first.backward_forward point)
  forward_backward point := (congrArg next.forward.apply (first.forward_backward (next.backward.apply point))).trans
    (next.forward_backward point)

section TwoAxes

variable {n : Nat} (first next : Fin (n+2)) (lower upper : Bool) (distinct : next ≠ first)

/-- Two different signed coordinates leave precisely the other clocks. -/
def distinctAxes : Iso (ClockCube.{u} n) (faceContext (both first next lower upper)) :=
  composeIso (remainingClocks (survivingAxis first next distinct) upper)
    (composeIso (survivingFace first next lower upper distinct) (staged first next lower upper))

theorem distinct_coordinates :
    (distinctAxes first next lower upper distinct).forward.thenMap (inclusion (both first next lower upper)) =
      (insert (survivingAxis first next distinct) upper : Map (ClockCube.{u} n) _).thenMap (insert first lower) := rfl

end TwoAxes

section PullbackChart

variable {K D R : Context.{u}} (clock : Map K D) (guard : Guard D)
  (chart : Iso R (faceContext guard))

abbrev chartName := chart.forward.thenMap (inclusion guard)

private theorem pulled_holds {d : Nat} (point : ((chartName guard chart).pullback clock).At d) :
    (pullFace guard clock).Holds point.val.1 := by
  change guard.Holds (clock.apply point.val.1)
  exact point.property ▸ (chart.forward.apply point.val.2).property

/-- After any external clock substitution, keep the old parameter and
    exactly the residual clocks; the pullback witness is the original profile. -/
def pullChart : Iso ((chartName guard chart).pullback clock) (faceContext (pullFace guard clock)) where
  forward := ⟨fun point => ⟨point.val.1, pulled_holds clock guard chart point⟩, fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨(point.val, chart.backward.apply ⟨clock.apply point.val, point.property⟩),
    congrArg Subtype.val (chart.forward_backward ⟨clock.apply point.val, point.property⟩)⟩,
    fun point sub => Subtype.ext (Prod.ext rfl ((chart.backward.natural ⟨clock.apply point.val, point.property⟩ sub).trans
      (congrArg chart.backward.apply (Subtype.ext (clock.natural point.val sub)))))⟩
  backward_forward point := Subtype.ext (Prod.ext rfl (by
    let witness := chart.forward.apply point.val.2
    have exactProbe : (⟨clock.apply point.val.1, pulled_holds clock guard chart point⟩ :
        (faceContext guard).At _) = witness := Subtype.ext point.property.symm
    exact (congrArg chart.backward.apply exactProbe).trans (chart.backward_forward point.val.2)))
  forward_backward _ := rfl

theorem pullChart_parameter : (pullChart clock guard chart).forward.thenMap (inclusion (pullFace guard clock)) =
    (chartName guard chart).pullbackProjection clock := rfl

end PullbackChart

section Lexical

variable (scope : Scope.{u}) (guard : Guard scope.base)

abbrev totalFace := pullFace guard scope.parameters

abbrev lexicalMap := inclusion (totalFace scope guard)

/-- Restrict the original lexical context and its external profile to
    the same actual face. Earlier locals keep their positions and names. -/
def restrictScope : Scope.{u} where
  base := faceContext guard
  total := faceContext (totalFace scope guard)
  parameters := ⟨fun point => ⟨scope.parameters.apply point.val, point.property⟩,
    fun point sub => Subtype.ext (scope.parameters.natural point.val sub)⟩
  locals := scope.locals.map (Value.weaken (lexicalMap scope guard))

theorem scope_variable (host : Host.{u}) (slot : Nat) :
    RawTerm.elaborate host (restrictScope scope guard) (.variable slot) =
      (RawTerm.elaborate host scope (.variable slot)).map (Value.weaken (lexicalMap scope guard)) :=
  List.getElem?_map

theorem scope_cover {d : Nat} (name : scope.total.At d) (active : guard.Holds (scope.parameters.apply name)) :
    ∃ point : (restrictScope scope guard).total.At d, (lexicalMap scope guard).apply point = name :=
  ⟨⟨name, active⟩, rfl⟩

end Lexical

section Evaluated

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope) (guard : Guard scope.base)

private abbrev guarded := guardShape site.input site.parameter guard

/-- The projected external parameter stays inside the same original guard
    during the entire motion of each native prefix arrow. -/
def parameterOn : Morphism (guarded site guard) (external P.paths (faceContext guard)) where
  map X := ⟨fun point => ⟨(site.parameter.map X).apply point.val, point.property⟩,
    fun point sub => Subtype.ext ((site.parameter.map X).natural point.val sub)⟩
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) (site.parameter.natural f))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun map => map.apply point.val) (site.parameter.preserves f))

private theorem chartActive (X : P.models.Obj) {d : Nat} (point : ((guarded site guard).space X).At d) :
    (totalFace scope guard).Holds ((site.chart X).apply point.val) := by
  change guard.Holds (scope.parameters.apply ((site.chart X).apply point.val))
  have read := congrArg (fun map => map.apply point.val) (site.over X)
  exact read.symm ▸ point.property

/-- This is the evaluated lexical corner, with native input the exact
    guard restriction and no newly chosen probe map. -/
def restrictSite : Site P.paths (restrictScope scope guard) where
  input := guarded site guard
  generated := .guard site.parameter guard site.generated
  parameter := parameterOn site guard
  chart X := ⟨fun point => ⟨(site.chart X).apply point.val, chartActive site guard X point⟩,
    fun point sub => Subtype.ext ((site.chart X).natural point.val sub)⟩
  over X := Map.equal_of_apply_eq fun point => Subtype.ext (congrArg (fun map => map.apply point.val) (site.over X))

def restricted : Substitution (restrictSite site guard) site :=
  ⟨guardInclusion site.input site.parameter guard, lexicalMap scope guard, fun _ => rfl⟩

end Evaluated

section CornerReplay

open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixCheckedBoundaries (Clause)
open SignatureNativePrefixCornerReplay (CommonCorner Replay)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawTerm} {read : CodeRead host site written} (first next : Clause read)

abbrev guard := meet first.face next.face

/-- The chart itself supplies every lexical probe of the active original
    intersection required by the strict corner rechecker. -/
theorem covers {d : Nat} (name : scope.total.At d) (left : first.face.Holds (scope.parameters.apply name))
    (right : next.face.Holds (scope.parameters.apply name)) :
    ∃ point : (restrictScope scope (guard first next)).total.At d,
      (lexicalMap scope (guard first next)).apply point = name :=
  scope_cover scope (guard first next) name ⟨left, right⟩

def commonCorner (source : RawTerm)
    (left : Replay (host := host) (corner := restrictScope scope (guard first next))
      (lexicalMap scope (guard first next)) source first.term.member)
    (right : Replay (host := host) (corner := restrictScope scope (guard first next))
      (lexicalMap scope (guard first next)) source next.term.member) :
    CommonCorner first next where
  corner := restrictScope scope (guard first next)
  change := lexicalMap scope (guard first next)
  covers := covers first next
  source := source
  left := left
  right := right

end CornerReplay

end
end NatCubical.Glue.Sections.SignatureNativePrefixSignedCornerCharts
