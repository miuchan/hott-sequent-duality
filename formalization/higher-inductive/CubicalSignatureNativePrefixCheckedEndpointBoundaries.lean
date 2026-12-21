import CubicalSignatureNativePrefixGuardedEndpointPaths
import CubicalSignatureNativePrefixSignedCornerCharts
import CubicalSignatureNativePrefixNativePullbackDisplays

namespace NatCubical.Glue.Sections.SignatureNativePrefixCheckedEndpointBoundaries

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism indices)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixTermExpressions (Member Substitution nativeObservation)
open SignatureKaposiKovacsDeclarativeApplications (PositiveCut ExternalCut)
open SignatureLexicalChartReindex (observeMember eraseCore_weaken_member)
open SignaturePositiveApplicationRecheck (observed_conversion)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativePrefixResolutionDescent (Guard Cover Overlap)
open SignatureNativePrefixGuardedEndpoints (Rule compileBoundary)
open SignatureNativePrefixNativePullbackDisplays (NativePullback)
open SignatureNativePrefixEvaluatedFibreLifts (lift lift_parameter lift_payload)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsDisplayedReflexiveMethodSource.MethodSource (instDecidableEqRawTerm)

universe u

noncomputable section

attribute [local instance] instDecidableEqRawTerm

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- Interpret the declared result code at the actual dependent output
    index. The chart retains the chosen family, including its Kan data. -/
structure Target (entry : Endpoint D) (host : Host.{u}) (site : Site P.paths scope) (written : RawTerm) where
  code : Term scope.total russellUniverse.{u}
  checked : RawTerm.code host scope written = some code
  index : Morphism site.input D
  names : ∀ X, (site.chart X).thenMap code.name = (index.map X).thenMap (entry.family X).classify

namespace Target

variable {declared : RawTerm} (target : Target entry host site declared)

theorem decoded (X : P.models.Obj) : Russell.decodeFibrant ((site.chart X).thenMap target.code.name) =
    (entry.family X).reindex (target.index.map X) :=
  (congrArg Russell.decodeFibrant (target.names X)).trans
    ((Russell.decodeFibrant_reindex _ _).symm.trans
      (congrArg (fun family => family.reindex (target.index.map X)) (Russell.decodeFibrant_classify (entry.family X))))

end Target

/-- A checked written expression has a full native value in the actual
    result total, which need not be the earlier native carrier. -/
structure ValueRead (motion : Motions entry) (host : Host.{u}) (site : Site P.paths scope) (written : RawTerm) where
  lexical : Value scope.total
  checked : RawTerm.elaborate host scope written = some lexical
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  erased : lexical.eraseCore = some (.member code member)
  native : Morphism site.input (total entry motion)
  observes : ∀ X, (site.chart X).thenMap (observeMember member) =
    (native.map X).thenMap (Russell.classifyTotal (entry.family X)).value

namespace ValueRead

variable {written : RawTerm} (read : ValueRead motion host site written)

abbrev index : Morphism site.input D := read.native.thenMap (projection entry motion)

theorem converted {declared : Term scope.total russellUniverse.{u}} {value : MemberAt declared.name}
    (selected : host.atMember declared read.lexical = some value) (X : P.models.Obj) :
    (site.chart X).thenMap (observeMember value) = (read.native.map X).thenMap (Russell.classifyTotal (entry.family X)).value := by
  have named : host.identity.member read.member = some value := by
    unfold Host.atMember at selected
    rw [read.erased] at selected
    exact selected
  exact (congrArg (site.chart X).thenMap (observed_conversion host.identity named)).trans (read.observes X)

end ValueRead

section Cut

variable {openedScope : Scope.{u}} {opened : Site P.paths openedScope} {bodySource : RawTerm}
  (sub : Substitution site opened) (body : ValueRead motion host opened bodySource)

/-- The remaining agreement is on the original lexical cut and generic
    body, in the common decoded universe before any model is chosen. -/
structure CutChart (outcome : Value scope.total) where
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  erased : outcome.eraseCore = some (.member code member)
  observed : observeMember member = sub.lexical.thenMap (observeMember body.member)

def CutChart.weakened : CutChart sub body (body.lexical.weaken sub.lexical) :=
  let found := eraseCore_weaken_member sub.lexical body.erased
  let name := Classical.choose found
  let result := Classical.choose_spec found
  ⟨name, Classical.choose result, (Classical.choose_spec result).1, (Classical.choose_spec result).2.observed⟩

variable {outcome : Value scope.total} (cut : CutChart sub body outcome)

def CutChart.read {raw : RawTerm} (checked : RawTerm.elaborate host scope raw = some outcome) :
    ValueRead motion host site raw where
  lexical := outcome
  checked := checked
  code := cut.code
  member := cut.member
  erased := cut.erased
  native := sub.arity.thenMap body.native
  observes X := (congrArg (site.chart X).thenMap cut.observed).trans
    ((congrArg (fun map => map.thenMap (observeMember body.member)) (sub.chart X)).trans
      (congrArg (sub.arity.map X).thenMap (body.observes X)))

end Cut

section Applications

variable {function argument bodySource : RawTerm} {fn outcome : Value scope.total}

/-- Perform the actual positive cut and compute the native application into
    an arbitrary interpreted output by substituting into its opened body. -/
def positive {domain : RawTerm} (read : CodeRead host site domain) (argumentRead : Member host site argument)
    {converted : MemberAt read.code.name} (chosen : host.atMember read.code argumentRead.lexical = some converted)
    (atIndex : ∀ X, argumentRead.index.map X = read.index.map X)
    (body : ValueRead motion host (site.positiveBinder read.code read.index read.agrees) bodySource)
    (functionRead : RawTerm.elaborate host scope function = some fn)
    (cut : PositiveCut host.identity fn argumentRead.lexical outcome)
    (chart : CutChart (Substitution.positive read argumentRead chosen atIndex) body outcome) :
    ValueRead motion host site (.positiveApply function argument) :=
  chart.read _ _ ((RawTerm.positive_apply_iff host scope function argument outcome).mpr
    ⟨fn, argumentRead.lexical, functionRead, argumentRead.checked, PositiveCut.exact.mp cut⟩)

def externalApply {token : Nat} {domain : Fibrant.{u+1,u} scope.base} (argument : Argument domain)
    (_selected : host.external.term scope.base token = some ⟨domain, argument⟩)
    (body : ValueRead motion host (site.externalBinder domain) bodySource)
    (functionRead : RawTerm.elaborate host scope function = some fn)
    (cut : ExternalCut host scope fn token outcome) (chart : CutChart (Substitution.external site argument) body outcome) :
    ValueRead motion host site (.externalApply function token) :=
  chart.read _ _ (by rw [RawTerm.elaborate, functionRead]; exact ExternalCut.exact.mp cut)

end Applications

section Clauses

variable {declared : RawTerm} (target : Target entry host site declared)

/-- A source clause checks against the original declared code and carries
    the actual morphism into its interpreted result fibre. -/
structure Clause (motion : Motions entry) where
  face : Guard scope.base
  written : RawTerm
  read : ValueRead motion host (onFace site face) written
  selected : MemberAt target.code.name
  checked : host.atMember target.code read.lexical = some selected
  atIndex : read.index = (guardInclusion site.input site.parameter face).thenMap target.index

namespace Clause

variable {target} (piece : Clause target motion)

/-- The host conversion produces the actual selected result member. A
    clause needs no separate annotation naming that converted member. -/
def ofRead (face : Guard scope.base) {written : RawTerm}
    (value : ValueRead motion host (onFace site face) written)
    (admitted : host.identity.converts value.code target.code.name)
    (atIndex : value.index = (guardInclusion site.input site.parameter face).thenMap target.index) :
    Clause target motion where
  face := face
  written := written
  read := value
  selected := host.identity.sound admitted ▸ value.member
  checked := by
    unfold Host.atMember
    rw [value.erased]
    exact (host.identity.member_eq_some value.member _).mpr ⟨admitted, rfl⟩
  atIndex := atIndex

theorem observes (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d)
    (active : piece.face.Holds ((site.parameter.map X).apply point)) :
    (Russell.classifyTotal (entry.family X)).value.apply ((piece.read.native.map X).apply ⟨point, active⟩) =
      (observeMember piece.selected).apply ((site.chart X).apply point) :=
  (congrArg (fun map => map.apply ⟨point, active⟩) (piece.read.converted piece.checked X)).symm

end Clause

end Clauses

section PositiveClause

variable {declared : RawTerm} (target : Target entry host site declared) (face : Guard scope.base)
  {domain function argument bodySource : RawTerm}
  (type : CodeRead host (onFace site face) domain) (argumentRead : Member host (onFace site face) argument)
  {converted : MemberAt type.code.name} (chosen : host.atMember type.code argumentRead.lexical = some converted)
  (atDomain : ∀ X, argumentRead.index.map X = type.index.map X)

variable {face} in
private abbrev selectedSub := Substitution.positive type argumentRead chosen atDomain

variable (body : ValueRead motion host ((onFace site face).positiveBinder type.code type.index type.agrees) bodySource)
  {fn outcome : Value scope.total} (functionRead : RawTerm.elaborate host scope function = some fn)
  (cut : PositiveCut host.identity fn argumentRead.lexical outcome)
  (chart : CutChart (selectedSub type argumentRead chosen atDomain) body outcome)

/-- The written positive application itself is a clause of the arbitrary
    output, with the result index computed from the opened body. -/
def positiveClause (admitted : host.identity.converts chart.code target.code.name)
    (typed : (selectedSub type argumentRead chosen atDomain).arity.thenMap body.index =
      (guardInclusion site.input site.parameter face).thenMap target.index) : Clause target motion :=
  Clause.ofRead face (positive type argumentRead chosen atDomain body functionRead cut chart) admitted typed

end PositiveClause

section ExistingNativeClause

variable {declared : RawTerm} (target : Target entry host site declared)
  (carrierIndex : Morphism D (indices P.paths)) (cartesian : NativePullback carrierIndex entry)
  {oldDeclared : RawTerm} {old : CodeRead host site oldDeclared}
  (source : SignatureNativePrefixCheckedBoundaries.Clause old)

private abbrev requested := (guardInclusion site.input site.parameter source.face).thenMap target.index

private theorem old_index (aligns : old.index = target.index.thenMap carrierIndex) :
    source.expression.morphism.thenMap (SignatureNativePrefixExpressions.projection P.paths) =
      (requested target source).thenMap carrierIndex := by
  apply Morphism.ext
  funext X
  exact (source.piece.over X).trans (congrArg (fun name : Morphism site.input (indices P.paths) =>
    ((guardInclusion site.input site.parameter source.face).map X).thenMap (name.map X)) aligns)

variable (aligns : old.index = target.index.thenMap carrierIndex)

private def liftRead : ValueRead cartesian.motion host (onFace site source.face) source.written where
  lexical := source.term.lexical
  checked := source.term.checked
  code := source.term.code
  member := source.term.member
  erased := source.term.erased
  native := lift cartesian.cartesian (requested target source) source.expression.morphism (old_index target carrierIndex source aligns)
  observes X := by
    have child := congrArg (fun map => (map.map X).thenMap (nativeObservation X))
      (lift_payload cartesian.cartesian (requested target source) source.expression.morphism (old_index target carrierIndex source aligns))
    exact (source.expression.whole_read X).trans (child.symm.trans
      (congrArg (fun map => ((lift cartesian.cartesian (requested target source) source.expression.morphism
        (old_index target carrierIndex source aligns)).map X).thenMap map) (cartesian.payload X)))

/-- A checked native-carrier clause is read in the new result family by
    its evaluated Cartesian map, keeping its typed source and payload. -/
def fromNative {member : MemberAt target.code.name}
    (converted : host.atMember target.code source.term.lexical = some member) : Clause target cartesian.motion :=
  ⟨source.face, source.written, liftRead target carrierIndex cartesian source aligns, member, converted,
    lift_parameter cartesian.cartesian (requested target source) source.expression.morphism (old_index target carrierIndex source aligns)⟩

end ExistingNativeClause

section LexicalCorners

open SignatureNativePrefixCornerReplay (Replay)

variable {declared : RawTerm} {target : Target entry host site declared} (first next : Clause target motion)

def LexicalAgree : Prop := ∀ {d : Nat} (point : scope.total.At d),
  first.face.Holds (scope.parameters.apply point) → next.face.Holds (scope.parameters.apply point) →
  (observeMember first.selected).apply point = (observeMember next.selected).apply point

theorem same_written (same : first.written = next.written) : LexicalAgree first next := by
  have read := Option.some.inj (first.read.checked.symm.trans
    ((congrArg (RawTerm.elaborate host scope) same).trans next.read.checked))
  have picked := Option.some.inj (first.checked.symm.trans ((congrArg (host.atMember target.code) read).trans next.checked))
  intro d point _ _
  exact congrArg (fun member => (observeMember member).apply point) picked

def Disjoint : Prop := ∀ {d : Nat} (point : scope.base.At d), first.face.Holds point → next.face.Holds point → False

theorem of_disjoint (disjoint : Disjoint first next) : LexicalAgree first next :=
  fun point left right => (disjoint (scope.parameters.apply point) left right).elim

structure Covered where
  corner : Scope.{u}
  change : Map corner.total scope.total
  covering : ∀ {d : Nat} (point : scope.total.At d), first.face.Holds (scope.parameters.apply point) →
    next.face.Holds (scope.parameters.apply point) → ∃ entry : corner.total.At d, change.apply entry = point
  source : RawTerm
  left : Replay (host := host) (corner := corner) change source first.selected
  right : Replay (host := host) (corner := corner) change source next.selected

abbrev intersection := SignatureNativePrefixSignedCornerCharts.meet first.face next.face

/-- On the original intersection the cover is computed from the actual
    signed conditions, leaving just the two independent lexical rechecks. -/
def Covered.restricted (source : RawTerm)
    (left : Replay (host := host) (corner := SignatureNativePrefixSignedCornerCharts.restrictScope scope (intersection first next))
      (SignatureNativePrefixSignedCornerCharts.lexicalMap scope (intersection first next)) source first.selected)
    (right : Replay (host := host) (corner := SignatureNativePrefixSignedCornerCharts.restrictScope scope (intersection first next))
      (SignatureNativePrefixSignedCornerCharts.lexicalMap scope (intersection first next)) source next.selected) : Covered first next :=
  ⟨SignatureNativePrefixSignedCornerCharts.restrictScope scope (intersection first next),
    SignatureNativePrefixSignedCornerCharts.lexicalMap scope (intersection first next),
    fun point lhs rhs => SignatureNativePrefixSignedCornerCharts.scope_cover scope (intersection first next) point ⟨lhs, rhs⟩,
    source, left, right⟩

variable {first next}

private theorem equal_observations {Γ : Context.{u}} {lhs rhs : Map Γ russellUniverse.{u}}
    {before : MemberAt lhs} {after : MemberAt rhs}
    (same : SignatureSurface.Synthesized.member lhs before = .member rhs after) :
    observeMember before = observeMember after := by
  cases same
  rfl

theorem Covered.agreement (replay : Covered first next) : LexicalAgree first next := by
  intro d point lhs rhs
  obtain ⟨parameter, read⟩ := replay.covering point lhs rhs
  have originals := Option.some.inj (replay.left.checked.symm.trans replay.right.checked)
  have exactMembers := Option.some.inj (replay.left.erased.symm.trans
    ((congrArg Value.eraseCore originals).trans replay.right.erased))
  have checked := equal_observations exactMembers
  have observations := replay.left.chart.observed.symm.trans (checked.trans replay.right.chart.observed)
  exact (congrArg (observeMember first.selected).apply read.symm).trans
    ((congrArg (fun map => map.apply parameter) observations).trans (congrArg (observeMember next.selected).apply read))

/-- The two clause values are equal because they lie over the same result
    index and the actual decoded lexical corner agrees. -/
theorem native_agreement (same : LexicalAgree first next) (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d)
    (lhs : first.face.Holds ((site.parameter.map X).apply point)) (rhs : next.face.Holds ((site.parameter.map X).apply point)) :
    (first.read.native.map X).apply ⟨point, lhs⟩ = (next.read.native.map X).apply ⟨point, rhs⟩ := by
  apply (Russell.classifyLift (entry.family X)).ext
  · have left := congrArg (fun map => (map.map X).apply ⟨point, lhs⟩) first.atIndex
    have right := congrArg (fun map => (map.map X).apply ⟨point, rhs⟩) next.atIndex
    exact left.trans right.symm
  · have chart := congrArg (fun map => map.apply point) (site.over X)
    exact (first.observes X point lhs).trans
      ((same ((site.chart X).apply point) ((congrArg first.face.Holds chart).mpr lhs)
        ((congrArg next.face.Holds chart).mpr rhs)).trans (next.observes X point rhs).symm)

end LexicalCorners

section Finite

variable {declared : RawTerm} {target : Target entry host site declared}

inductive Evidence (first next : Clause target motion) where
  | disjoint : Disjoint first next → Evidence first next
  | covered : Covered first next → Evidence first next

theorem Evidence.agrees {first next : Clause target motion} : Evidence first next → LexicalAgree first next
  | .disjoint empty => of_disjoint first next empty
  | .covered common => common.agreement

variable (select : ∀ first next : Clause target motion, Option (Evidence first next))

def Available (first next : Clause target motion) : Prop :=
  first.written = next.written ∨ (select first next).isSome

private instance availableDecidable (first next : Clause target motion) : Decidable (Available select first next) := by
  unfold Available
  infer_instance

private theorem available_agrees {first next : Clause target motion} (allowed : Available select first next) :
    LexicalAgree first next := by
  rcases allowed with same | read
  · exact same_written first next same
  · obtain ⟨evidence, _⟩ := Option.isSome_iff_exists.mp read
    exact evidence.agrees

def check (clauses : List (Clause target motion)) : Option (PLift (clauses.Pairwise LexicalAgree)) :=
  if allowed : clauses.Pairwise (Available select) then
    some ⟨List.Pairwise.imp (S := LexicalAgree) (fun allowed => available_agrees select allowed) allowed⟩
  else none

theorem check_exact (clauses : List (Clause target motion)) :
    (check select clauses).isSome ↔ clauses.Pairwise (Available select) := by
  by_cases allowed : clauses.Pairwise (Available select) <;> simp [check, allowed]

open SignatureNativePrefixResolutionDescent (finite union enter)

variable (clauses : List (Clause target motion))

abbrev faces (i : Fin clauses.length) := (clauses.get i).face

abbrev full := union (clauses.map Clause.face)

theorem cover : Cover (full clauses) (faces clauses) := by
  constructor
  intro d point
  have exact := (finite (clauses.map Clause.face)).visible point
  refine exact.trans ⟨?_, ?_⟩
  · rintro ⟨i, found⟩
    let selected : Fin clauses.length := ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
    refine ⟨selected, ?_⟩
    change ((clauses.map Clause.face)[i.val]'i.isLt).Holds point at found
    change (clauses[i.val]'selected.isLt).face.Holds point
    rw [List.getElem_map] at found
    exact found
  · rintro ⟨i, found⟩
    let selected : Fin (clauses.map Clause.face).length := ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
    refine ⟨selected, ?_⟩
    change ((clauses.map Clause.face)[i.val]'selected.isLt).Holds point
    rw [List.getElem_map]
    exact found

abbrev pieces (i : Fin clauses.length) := (clauses.get i).read.native

private theorem overlap (checked : clauses.Pairwise LexicalAgree) : Overlap site.parameter (pieces clauses) := by
  intro i j X d point lhs rhs
  have lexical := List.pairwise_iff_getElem.mp checked
  rcases Nat.lt_trichotomy i.val j.val with earlier | equal | later
  · exact native_agreement (lexical i.val j.val i.isLt j.isLt earlier) X point lhs rhs
  · have same : i = j := Fin.ext equal
    subst j
    rfl
  · exact (native_agreement (lexical j.val i.val j.isLt i.isLt later) X point rhs lhs).symm

/-- A successful finite lexical check produces the actual strict rule in
    the original interpreted output family. -/
def rule (checked : clauses.Pairwise LexicalAgree) : Rule entry motion :=
  compileBoundary site.parameter target.index (cover clauses) (pieces clauses) (overlap clauses checked)
    (fun i => (clauses.get i).atIndex)

def compile : Option (Rule entry motion) := (check select clauses).map fun allowed => rule clauses allowed.down

theorem compile_exact : (compile select clauses).isSome ↔ clauses.Pairwise (Available select) := by
  rw [compile, Option.isSome_map]
  exact check_exact select clauses

theorem source_reads (checked : clauses.Pairwise LexicalAgree) (i : Fin clauses.length) :
    (enter site.parameter (cover clauses) i).thenMap (rule clauses checked).boundary = (clauses.get i).read.native :=
  SignatureNativePrefixGuardedEndpoints.boundary_reads site.parameter target.index (cover clauses)
    (pieces clauses) (overlap clauses checked) (fun k => (clauses.get k).atIndex) i

theorem source_observation (checked : clauses.Pairwise LexicalAgree) (i : Fin clauses.length) (X : P.models.Obj)
    {d : Nat} (point : (site.input.space X).At d) (active : (faces clauses i).Holds ((site.parameter.map X).apply point)) :
    (Russell.classifyTotal (entry.family X)).value.apply (((enter site.parameter (cover clauses) i).thenMap
      (rule clauses checked).boundary).map X |>.apply ⟨point, active⟩) =
    (observeMember (clauses.get i).selected).apply ((site.chart X).apply point) :=
  (congrArg (fun move => (Russell.classifyTotal (entry.family X)).value.apply ((move.map X).apply ⟨point, active⟩))
    (source_reads clauses checked i)).trans ((clauses.get i).observes X point active)

open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixGuardedEndpoints (TerminalFibres adjoin)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)

/-- Install the rule obtained from the actual typed source in the strict
    prefix. The interpretation still supplies its path and matching lifts. -/
def adjoinChecked (checked : clauses.Pairwise LexicalAgree) (names : Naming entry motion)
    (terminal : TerminalFibres (rule clauses checked) P.terminal.obj)
    (arity : P.Supported D) (supports : EndpointSupport P entry) : Prefix B :=
  adjoin (rule clauses checked) names terminal arity supports

end Finite

end
end NatCubical.Glue.Sections.SignatureNativePrefixCheckedEndpointBoundaries
