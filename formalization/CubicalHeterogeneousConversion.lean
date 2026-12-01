import CubicalDirectedConversion
import CubicalLocalChartSoundness

namespace NatCubical.DependentVectors

open BoundSides (Profile)
open SimpleFunctions (RelatedValuationsWith SimpleEq SymbolicValuation singleChart)

/-- A comparison at different intrinsic families. The witnesses agree
    after interpreting the family equation as a type equality on the chart. -/
structure LocalChartComparison (chart : Profile d) {ctx : LocalContext Γ d} {leftFamily rightFamily : Family Γ d}
    (left : LocalTerm Γ d ctx leftFamily) (right : LocalTerm Γ d ctx rightFamily) where
  families : FamilyEq chart leftFamily rightFamily
  eval_heq : ∀ {v : Nat} (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary ctx), CCHMGeometry.Consistent (BoundSides.signed chart) →
    RelatedValuationsWith (singleChart d) chart ordinary ordinary →
    HEq (left.eval numbers ordinary locals) (right.eval numbers ordinary locals)

def LocalChartComparison.castLeft {chart : Profile d} {left : LocalTerm Γ d ctx leftFamily}
    {right : LocalTerm Γ d ctx rightFamily} (comparison : LocalChartComparison chart left right) :
    ConvertedLocalTerm chart ctx rightFamily :=
  ⟨leftFamily, left, comparison.families⟩

theorem LocalChartComparison.eval_castLeft_eq {chart : Profile d} {left : LocalTerm Γ d ctx leftFamily}
    {right : LocalTerm Γ d ctx rightFamily} (comparison : LocalChartComparison chart left right)
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart))
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ) (locals : LocalValuation numbers ordinary ctx)
    (stable : RelatedValuationsWith (singleChart d) chart ordinary ordinary) :
    comparison.castLeft.eval valid numbers ordinary locals stable = right.eval numbers ordinary locals :=
  eq_of_heq ((cast_heq _ _).trans (comparison.eval_heq numbers ordinary locals valid stable))

private theorem LocalChartComparison.refl (chart : Profile d) (term : LocalTerm Γ d ctx family) :
    LocalChartComparison chart term term :=
  ⟨FamilyEq.refl chart family, fun _ _ _ _ _ => HEq.rfl⟩

private theorem indexValue_eq {chart : Profile d} {first next : NatIndex Γ d} (indices : SimpleEq chart first next)
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (valid : CCHMGeometry.Consistent (BoundSides.signed chart))
    (stable : RelatedValuationsWith (singleChart d) chart ordinary ordinary) :
    indexValue numbers ordinary first = indexValue numbers ordinary next :=
  (indices.evalSymbolic_soundWith (fun _ member => member) stable).readNat valid numbers

private theorem LocalChartComparison.replicate {chart : Profile d} {first next : NatIndex Γ d}
    {left right : LocalTerm Γ d ctx (.base .nat)} (indices : SimpleEq chart first next)
    (elements : LocalChartComparison chart left right) :
    LocalChartComparison chart (.replicate first left) (.replicate next right) :=
  ⟨.vec indices, fun numbers ordinary locals valid stable =>
    finConst_heq (indexValue_eq indices numbers ordinary valid stable)
      (eq_of_heq (elements.eval_heq numbers ordinary locals valid stable))⟩

private theorem LocalChartComparison.cons {chart : Profile d} {first next : NatIndex Γ d}
    {leftHead rightHead : LocalTerm Γ d ctx (.base .nat)}
    {leftTail : LocalTerm Γ d ctx (.vec first)} {rightTail : LocalTerm Γ d ctx (.vec next)}
    (indices : SimpleEq chart first next) (heads : LocalChartComparison chart leftHead rightHead)
    (tails : LocalChartComparison chart leftTail rightTail) :
    LocalChartComparison chart (.cons leftHead leftTail) (.cons rightHead rightTail) :=
  ⟨.vec (.natArgs _ _ (fun _ => indices)), fun numbers ordinary locals valid stable =>
    finCons_heq (indexValue_eq indices numbers ordinary valid stable)
      (eq_of_heq (heads.eval_heq numbers ordinary locals valid stable)) (tails.eval_heq numbers ordinary locals valid stable)⟩

private theorem LocalChartComparison.head {chart : Profile d} {first next : NatIndex Γ d}
    {left : LocalTerm Γ d ctx (.vec (natSucc first))} {right : LocalTerm Γ d ctx (.vec (natSucc next))}
    (indices : SimpleEq chart first next) (values : LocalChartComparison chart left right) :
    LocalChartComparison chart (.head left) (.head right) :=
  ⟨.base .nat, fun numbers ordinary locals valid stable =>
    heq_of_eq (finHead_eq (indexValue_eq indices numbers ordinary valid stable)
      (values.eval_heq numbers ordinary locals valid stable))⟩

private theorem LocalChartComparison.tail {chart : Profile d} {first next : NatIndex Γ d}
    {left : LocalTerm Γ d ctx (.vec (natSucc first))} {right : LocalTerm Γ d ctx (.vec (natSucc next))}
    (indices : SimpleEq chart first next) (values : LocalChartComparison chart left right) :
    LocalChartComparison chart (.tail left) (.tail right) :=
  ⟨.vec indices, fun numbers ordinary locals valid stable =>
    finTail_heq (indexValue_eq indices numbers ordinary valid stable)
      (values.eval_heq numbers ordinary locals valid stable)⟩

private theorem LocalChartComparison.lamOf {chart : Profile d} {ctx : LocalContext Γ d}
    {leftCtx rightCtx : LocalContext (.nat :: Γ) d} {leftFamily rightFamily : Family (.nat :: Γ) d}
    {left : LocalTerm (.nat :: Γ) d leftCtx leftFamily} {right : LocalTerm (.nat :: Γ) d rightCtx rightFamily}
    (leftExtension : ctx.weakenNat = leftCtx) (rightExtension : ctx.weakenNat = rightCtx)
    (bodies : LocalChartComparison chart left (right.castContext (rightExtension.symm.trans leftExtension))) :
    LocalChartComparison chart (.lamOf left leftExtension) (.lamOf right rightExtension) := by
  cases leftExtension
  cases rightExtension
  refine ⟨.piNat bodies.families, ?_⟩
  intro _ numbers ordinary locals valid stable
  apply function_heq
  · funext argument
    exact bodies.families.eval_eq valid numbers (stable.extend (A := .nat) rfl (.refl argument.typed))
  · intro argument
    exact bodies.eval_heq numbers (ordinary.extend (A := .nat) argument) (locals.weaken argument) valid
      (stable.extend (A := .nat) rfl (.refl argument.typed))

private theorem LocalChartComparison.appOf {chart : Profile d} {leftBody rightBody : Family (.nat :: Γ) d}
    {leftResult rightResult : Family Γ d} {left : LocalTerm Γ d ctx (.piNat leftBody)}
    {right : LocalTerm Γ d ctx (.piNat rightBody)} {leftIndex rightIndex : NatIndex Γ d}
    (leftCut : leftBody.instantiate leftIndex = leftResult) (rightCut : rightBody.instantiate rightIndex = rightResult)
    (sameIndex : leftIndex = rightIndex) (functions : LocalChartComparison chart left right) :
    LocalChartComparison chart (.appOf left leftIndex leftCut) (.appOf right rightIndex rightCut) := by
  cases sameIndex
  cases leftCut
  cases rightCut
  have bodies : FamilyEq chart leftBody rightBody := by cases functions.families with | piNat eq => exact eq
  refine ⟨bodies.instantiate (.refl _), ?_⟩
  intro _ numbers ordinary locals valid stable
  refine (left.eval_app leftIndex numbers ordinary locals).trans
    (HEq.trans ?_ (right.eval_app leftIndex numbers ordinary locals).symm)
  apply application_heq _ (functions.eval_heq numbers ordinary locals valid stable) rfl
  funext argument
  exact bodies.eval_eq valid numbers (stable.extend (A := .nat) rfl (.refl argument.typed))

private def checkedIndexEquation (context : NatContext Γ) (chart : Profile d) (first next : NatIndex Γ d) :
    Option (PLift (SimpleEq chart first next)) :=
  if accepted : checkFamily context chart (.vec first) (.vec next) = true then
    some ⟨by
      have families := (checkFamily_iff context chart (.vec first) (.vec next)).mp accepted
      cases families with | vec eq => exact eq⟩
  else none

private def literalChartComparison (chart : Profile d) (left : LocalTerm Γ d ctx leftFamily)
    (right : LocalTerm Γ d ctx rightFamily) : Option (PLift (LocalChartComparison chart left right)) :=
  if families : leftFamily = rightFamily then
    letI : DecidableEq (LocalTerm Γ d ctx rightFamily) := localTermDecidableEq
    if terms : left.castFamily families = right then
      some ⟨by
        cases families
        change left = right at terms
        subst right
        exact LocalChartComparison.refl chart left⟩
    else none
  else none

private theorem literalChartComparison_self (chart : Profile d) (term : LocalTerm Γ d ctx family) :
    (literalChartComparison chart term term).isSome = true := by
  simp [literalChartComparison, LocalTerm.castFamily]

private def compareChartStructure (context : NatContext Γ) (chart : Profile d)
    (left : LocalTerm Γ d ctx leftFamily) (right : LocalTerm Γ d ctx rightFamily) :
    Option (PLift (LocalChartComparison chart left right)) :=
  (literalChartComparison chart left right).orElse fun _ =>
    match left, right with
    | .replicate first left, .replicate next right => do
      let indices ← checkedIndexEquation context chart first next
      let elements ← compareChartStructure context chart left right
      return ⟨LocalChartComparison.replicate indices.down elements.down⟩
    | .cons (length := first) leftHead leftTail, .cons (length := next) rightHead rightTail => do
      let indices ← checkedIndexEquation context chart first next
      let heads ← compareChartStructure context chart leftHead rightHead
      let tails ← compareChartStructure context chart leftTail rightTail
      return ⟨LocalChartComparison.cons indices.down heads.down tails.down⟩
    | .head (length := first) left, .head (length := next) right => do
      let indices ← checkedIndexEquation context chart first next
      let vectors ← compareChartStructure context chart left right
      return ⟨LocalChartComparison.head indices.down vectors.down⟩
    | .tail (length := first) left, .tail (length := next) right => do
      let indices ← checkedIndexEquation context chart first next
      let vectors ← compareChartStructure context chart left right
      return ⟨LocalChartComparison.tail indices.down vectors.down⟩
    | .lamOf left leftExtension, .lamOf right rightExtension => do
      let compared ← compareChartStructure (.extend context) chart left
        (right.castContext (rightExtension.symm.trans leftExtension))
      return ⟨LocalChartComparison.lamOf leftExtension rightExtension compared.down⟩
    | .appOf left first leftCut, .appOf right next rightCut =>
      letI : DecidableEq (NatIndex Γ d) := SimpleFunctions.termDecidableEq
      if indices : first = next then do
        let functions ← compareChartStructure context chart left right
        return ⟨LocalChartComparison.appOf leftCut rightCut indices functions.down⟩
      else none
    | _, _ => none
termination_by structural left

private theorem compareChartStructure_self (context : NatContext Γ) (chart : Profile d)
    (term : LocalTerm Γ d ctx family) : (compareChartStructure context chart term term).isSome = true := by
  have found := literalChartComparison_self chart term
  cases term <;>
    change ((literalChartComparison chart _ _).orElse _).isSome = true <;>
    cases tested : literalChartComparison chart _ _ <;>
    simp_all [Option.orElse]

private theorem LocalChartComparison.fromNormal {chart : Profile d} {left : LocalTerm Γ d ctx leftFamily}
    {right : LocalTerm Γ d ctx rightFamily}
    (compared : LocalChartComparison chart (normalizeLocalContext left).result (normalizeLocalContext right).result) :
    LocalChartComparison chart left right :=
  ⟨compared.families, fun numbers ordinary locals valid stable =>
    (heq_of_eq (localContextSteps_eval_eq (normalizeLocalContext left).reached numbers ordinary locals)).trans
      ((compared.eval_heq numbers ordinary locals valid stable).trans
        (heq_of_eq (localContextSteps_eval_eq (normalizeLocalContext right).reached numbers ordinary locals)).symm)⟩

/-- Decide whether the selected constructor comparison certifies
    conversion. A success carries both the chart family equation and
    equality of interpreted values after transport. -/
def checkLocalChartConversion (context : NatContext Γ) (chart : Profile d)
    (left : LocalTerm Γ d ctx leftFamily) (right : LocalTerm Γ d ctx rightFamily) :
    Option (PLift (LocalChartComparison chart left right)) :=
  (compareChartStructure context chart (normalizeLocalContext left).result (normalizeLocalContext right).result).map
    fun compared => ⟨LocalChartComparison.fromNormal compared.down⟩

theorem checkLocalChartConversion_sound (context : NatContext Γ) (chart : Profile d)
    (left : LocalTerm Γ d ctx leftFamily) (right : LocalTerm Γ d ctx rightFamily)
    (accepted : (checkLocalChartConversion context chart left right).isSome = true) :
    LocalChartComparison chart left right :=
  ((checkLocalChartConversion context chart left right).get accepted).down

theorem checkLocalChartConversion_acceptsDirected (context : NatContext Γ) (chart : Profile d)
    {left right : LocalTerm Γ d ctx family} (same : LocalDirectedConversion left right) :
    (checkLocalChartConversion context chart left right).isSome = true := by
  simp only [checkLocalChartConversion, Option.isSome_map]
  rw [(localDirectedConversion_iff_normalForms_eq left right).mp same]
  exact compareChartStructure_self context chart (normalizeLocalContext right).result

private theorem LocalChartComparison.fromReplica {chart : Profile d} {length : NatIndex Γ d}
    {value : LocalTerm Γ d ctx (.base .nat)} {right : LocalTerm Γ d ctx rightFamily}
    (replica : LocalChartReplica chart length value)
    (compared : LocalChartComparison chart replica.computed.result right) :
    LocalChartComparison chart (.replicate length value) right := by
  refine ⟨(FamilyEq.vec replica.converts).trans compared.families, ?_⟩
  intro _ numbers ordinary locals valid stable
  have evaluated := replica.eval_eq valid numbers ordinary locals stable
  exact (heq_of_eq evaluated.symm).trans
    ((cast_heq _ _).trans (compared.eval_heq numbers ordinary locals valid stable))

/-- Compare a replica by first exposing and normalizing its index on the
    chart. This can expose a constructor needed by the comparison. -/
def checkLocalChartReplicaConversion (context : NatContext (List.replicate v .nat)) (chart : Profile d)
    (length : NatIndex (List.replicate v .nat) d) (value : LocalTerm (List.replicate v .nat) d ctx (.base .nat))
    (right : LocalTerm (List.replicate v .nat) d ctx rightFamily) :
    Option (PLift (LocalChartComparison chart (.replicate length value) right)) :=
  let replica := normalizeLocalReplicaOn chart length value
  (checkLocalChartConversion context chart replica.computed.result right).map
    fun compared => ⟨LocalChartComparison.fromReplica replica compared.down⟩

namespace Examples

private def ordinaryNat : NatContext [.nat] := .extend .empty
private def unboxed : NatIndex [.nat] 1 := .var .here

private def boxCode : BoundSides.Expr 1 1 :=
  .box (.var 0) (.cons [(0, true)] (.var 0) .empty)

private theorem boxTyped : BoundSides.Typed boxCode :=
  BoundSides.Typed.singletonBox [(0, true)] (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

private def boxed : NatIndex [.nat] 1 := .natOp boxCode boxTyped (fun _ => unboxed)

private theorem boxed_eq : SimpleEq [(0, true)] boxed unboxed := by
  have native : BoundSides.Eqn [(0, true)] boxCode (.var 0) :=
    .full (branch := ([(0, true)], .var 0)) boxTyped List.mem_cons_self (fun _ member => member)
  exact (SimpleEq.payload native (fun _ => unboxed)).trans (SimpleEq.input 0 (fun _ => unboxed))

private def hypotheses : LocalContext [.nat] 1 := [.vec (natSucc unboxed)]

private def element : LocalTerm [.nat] 1 hypotheses (.base .nat) := .head (.var .here)

private def leftReplica : LocalTerm [.nat] 1 hypotheses (.vec boxed) := .replicate boxed element
private def rightReplica : LocalTerm [.nat] 1 hypotheses (.vec unboxed) := .replicate unboxed element

example : (Family.vec boxed : Family [.nat] 1) ≠ .vec unboxed := by
  intro same
  have indices := Family.vec.inj same
  cases indices

example : LocalChartComparison [(0, true)] leftReplica rightReplica :=
  LocalChartComparison.replicate boxed_eq (LocalChartComparison.refl _ element)

#guard (checkLocalChartConversion ordinaryNat [(0, true)] leftReplica rightReplica).isSome
#guard !(checkLocalChartConversion ordinaryNat [] leftReplica rightReplica).isSome

private def successorBox : BoundSides.Expr 1 1 :=
  .box (.succ (.var 0)) (.cons [(0, true)] (.succ (.var 0)) .empty)

private theorem successorBoxTyped : BoundSides.Typed successorBox :=
  BoundSides.Typed.singletonBox [(0, true)] (.succ (.var 0)) (.succ (.var 0))
    (.succ (.var 0)) (.succ (.var 0)) (.refl (.succ (.var 0)))

private def boxedSuccessor : NatIndex [.nat] 1 := .natOp successorBox successorBoxTyped (fun _ => unboxed)

private def successorReplica : LocalTerm [.nat] 1 hypotheses (.vec (natSucc unboxed)) :=
  .replicate (natSucc unboxed) element

#guard !(checkLocalChartConversion ordinaryNat [(0, true)] (.replicate boxedSuccessor element) successorReplica).isSome
#guard (checkLocalChartReplicaConversion (v := 1) ordinaryNat [(0, true)] boxedSuccessor element successorReplica).isSome

end Examples

end NatCubical.DependentVectors
