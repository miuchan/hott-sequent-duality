import CubicalNormalCodeComparison
import CubicalOpenNatConversion

namespace NatCubical.Glue.Sections.NormalCodeComparison.OpenNat

open BoundSides (CubeSub Dimension)
open OpenNatElimination (Conversion Normal Neutral Source NormalEnv SourceEnv)

mutual

def encodeNormal (d : Nat) : Normal variables → Template d
  | .zero => .atom 0
  | .succ child => .pair (.atom 1) (encodeNormal d child)
  | .neutral code => .pair (.atom 2) (encodeNeutral d code)

def encodeNeutral (d : Nat) : Neutral variables → Template d
  | .var index => .pair (.atom 3) (.atom index.val)
  | .stopped input zero method =>
    .pair (.atom 4) (.pair (encodeNeutral d input) (.pair (encodeNormal d zero) (encodeNormal d method)))

end

mutual

def decodeNormal (variables : Nat) : View d → Option (Normal variables)
  | .atom 0 => some .zero
  | .pair (.atom 1) child => (decodeNormal variables child).map .succ
  | .pair (.atom 2) code => (decodeNeutral variables code).map .neutral
  | _ => none

def decodeNeutral (variables : Nat) : View d → Option (Neutral variables)
  | .pair (.atom 3) (.atom index) =>
    if bounded : index < variables then some (.var ⟨index, bounded⟩) else none
  | .pair (.atom 4) (.pair input (.pair zero method)) => do
    let input ← decodeNeutral variables input
    let zero ← decodeNormal variables zero
    let method ← decodeNormal (variables+2) method
    return .stopped input zero method
  | _ => none

end

mutual

theorem decode_encodeNormal (sub : CubeSub d e) :
    (normal : Normal variables) → decodeNormal variables ((encodeNormal d normal).read sub) = some normal
  | .zero => rfl
  | .succ child => by
    simp only [encodeNormal, Template.read, decodeNormal, decode_encodeNormal sub child]
    rfl
  | .neutral code => by
    simp only [encodeNormal, Template.read, decodeNormal, decode_encodeNeutral sub code]
    rfl

theorem decode_encodeNeutral (sub : CubeSub d e) :
    (code : Neutral variables) → decodeNeutral variables ((encodeNeutral d code).read sub) = some code
  | .var index => by
    simp only [encodeNeutral, Template.read, decodeNeutral, dite_eq_left index.isLt]
  | .stopped input zero method => by
    simp only [encodeNeutral, Template.read, decodeNeutral, decode_encodeNeutral sub input,
      decode_encodeNormal sub zero, decode_encodeNormal sub method]
    rfl

end

theorem encodeNormal_reads_eq_iff (first next : Normal variables) (sub : CubeSub d e) :
    (encodeNormal d first).read sub = (encodeNormal d next).read sub ↔ first = next := by
  constructor
  · intro same
    exact Option.some.inj ((decode_encodeNormal sub first).symm.trans
      ((congrArg (decodeNormal variables) same).trans (decode_encodeNormal sub next)))
  · rintro rfl
    rfl

def checkNormal (d : Nat) (first next : Normal variables) : Bool :=
  Recipe.checkEquality .top (.fixed (encodeNormal d first)) (.fixed (encodeNormal d next))

theorem checkNormal_iff (d : Nat) (first next : Normal variables) :
    checkNormal d first next = true ↔ first = next := by
  rw [checkNormal, Recipe.checkEquality_iff]
  constructor
  · intro same
    exact (encodeNormal_reads_eq_iff _ _ (CubeSub.identity : CubeSub d d)).mp (same CubeSub.identity rfl)
  · intro same e sub _
    exact (encodeNormal_reads_eq_iff _ _ sub).mpr same

def checkSource (first next : Source d variables) : Bool :=
  checkNormal d first.normalize next.normalize

theorem checkSource_iff (first next : Source d variables) :
    checkSource first next = true ↔ first.normalize = next.normalize :=
  checkNormal_iff d first.normalize next.normalize

theorem checkSource_iff_conversion (first next : Source d variables) :
    checkSource first next = true ↔ Conversion d first next :=
  (checkSource_iff first next).trans (Conversion.iff_normalize first next).symm

/-- Compare source readbacks after ordinary hereditary substitution.
Equalities created by variable contraction are tested in the new scope. -/
def checkAfter (first next : Source d source) (env : NormalEnv source target) : Bool :=
  checkNormal d (first.normalize.substitute env) (next.normalize.substitute env)

theorem checkAfter_iff (first next : Source d source) (env : NormalEnv source target) :
    checkAfter first next env = true ↔ first.normalizeWith env = next.normalizeWith env := by
  rw [checkAfter, checkNormal_iff, first.normalize_substitute, next.normalize_substitute]

theorem checkAfter_source_iff (first next : Source d source) (arguments : SourceEnv d source target) :
    checkAfter first next (fun name => (arguments name).normalize) = true ↔
      Conversion d (first.plug arguments) (next.plug arguments) := by
  rw [checkAfter_iff, Conversion.iff_normalize]
  simp only [Source.normalize, Source.normalize_plug]

theorem checkAfter_accepts_conversion (first next : Source d source) (env : NormalEnv source target)
    (equation : OpenNatElimination.Conversion d first next) : checkAfter first next env = true :=
  (checkAfter_iff _ _ _).mpr (equation.normalizeWith env)

theorem checkAfter_reindex (first next : Source d source) (env : NormalEnv source target)
    (sub : CubeSub d e) : checkAfter (first.reindex sub) (next.reindex sub) env = checkAfter first next env := by
  rw [Bool.eq_iff_iff, checkAfter_iff, checkAfter_iff, first.normalizeWith_reindex, next.normalizeWith_reindex]

theorem checkAfter_comp (first next : Source d source) (env : NormalEnv source target)
    (more : NormalEnv target final) :
    checkAfter first next (fun name => (env name).substitute more) =
      checkNormal d ((first.normalize.substitute env).substitute more)
        ((next.normalize.substitute env).substitute more) := by
  unfold checkAfter
  rw [Normal.substitute_comp, Normal.substitute_comp]

theorem checkSource_sound (first next : Source d variables) (same : checkSource first next = true)
    (environment : RecursiveAnnotatedNat.Environment variables) :
    first.eval environment = next.eval environment :=
  (first.normalize_sound environment).symm.trans
    ((congrArg (fun normal : Normal variables => normal.eval environment) ((checkSource_iff _ _).mp same)).trans
      (next.normalize_sound environment))

namespace Example

private def coordinate : Dimension 1 := .literal 0 true
private def insideName : Dimension 2 := .literal 1 true
private def boundName : Dimension 2 := .literal 0 true

private def body : Template 2 := .pair (.atom 7) (.dimension boundName)

private def selected : Recipe 1 :=
  .bind (.choose (.face insideName) (.fixed body) (.fixed (.atom 8)))

private def required : Recipe 1 := .bind (.fixed body)

#guard Recipe.checkEquality coordinate selected required
#guard !(Recipe.checkEquality .top selected required)

private def contradictory : Dimension 1 := .meet coordinate coordinate.neg

#guard Recipe.checkEquality .top (.fixed (.face contradictory)) (.fixed (.face .bottom))
#guard !(Recipe.checkEquality .top (.fixed (.dimension contradictory)) (.fixed (.dimension .bottom)))

private def firstMethod : Normal 1 :=
  .neutral (.stopped (.var 0) .zero (.succ (.variable 0)))

private def nextMethod : Normal 1 :=
  .neutral (.stopped (.var 0) .zero (.succ (.variable 1)))

#guard !(Recipe.checkEquality (.top : Dimension 1)
  (.fixed (encodeNormal 1 firstMethod)) (.fixed (encodeNormal 1 nextMethod)))

private def twoVarsLeft : Source 1 2 := .var 0
private def twoVarsRight : Source 1 2 := .var 1

private def identifyVars : NormalEnv 2 1 :=
  fun _ => .variable 0

#guard !(checkSource twoVarsLeft twoVarsRight)
#guard checkAfter twoVarsLeft twoVarsRight identifyVars
#guard checkAfter (twoVarsLeft.reindex (fun _ => .literal 0 false : CubeSub 1 1))
  (twoVarsRight.reindex (fun _ => .literal 0 false : CubeSub 1 1)) identifyVars

end Example
end NatCubical.Glue.Sections.NormalCodeComparison.OpenNat
