import CubicalNativeOrdinaryRightFibreReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryRightFibreSpines

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open GeneratedFormation (Names Resolver)
open WrittenNat (Recognizer)
open AutomaticOrdinaryCuts (Receipt readReceipt)
open NativeCutProof (Step ofReading OrdinarySpecializationReplay)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Frame Located Marker)
open OrdinaryRightFibreReplay.Plan (replayRoot)
open OrdinaryRightFibreReplay.NativeFrame (through specializeConvert specializePairRight)
open SimpleFunctions (ReductionPath)

noncomputable section

/-- A literal right spine of ascribed dependent pairs with checked conversions.
    The index remembers the entire original source, including its formations. -/
inductive Spine {n d : Nat} : Source .synth n d → Type where
  | leaf (body : Source .synth n d) : Spine body
  | pair (type : Source (.russell .formation) n d) (left : Source .check n d)
      {right : Source .synth n d} (rest : Spine right) :
      Spine (.ascribe type (.pair left (.convert right)))

/-- Descend the actual written right fields before consulting the principal rules. -/
def Spine.parse {n d : Nat} (term : Source .synth n d) : Spine term :=
  match term with
  | .ascribe type (.pair left (.convert right)) => .pair type left (.parse right)
  | term => .leaf term
termination_by term.nodes
decreasing_by simp only [Source.nodes]; omega

abbrev specialize (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) :
    NativeCutProof ctx.target :=
  (ofReading reading).structuralSpecialization ctx.target ctx.geometry.map

private theorem specialize_proof (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) :
    (specialize ctx reading).proof =
      (reading.term.read.eliminateAlong ctx.target ctx.geometry.map).allowCuts := by
  change (reading.term.read.allowCuts.normalizeCuts.eliminateAlong ctx.target ctx.geometry.map).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]

/-- The frame records the native constructors through which the leaf specializes.
    A replacement of that leaf is still a well-typed replacement of the whole. -/
structure Plan (ctx : SubstitutionContext) (outer : SurfaceReading ctx.source) where
  inner : SurfaceReading ctx.source
  receipt : Receipt (ofReading inner)
  frame : Frame (specialize ctx inner).proof (specialize ctx outer).proof

namespace Plan

variable {ctx : SubstitutionContext} {outer : SurfaceReading ctx.source}

def atLeaf (receipt : Receipt (ofReading outer)) : Plan ctx outer :=
  ⟨outer, receipt, ⟨id, rfl, id⟩⟩

variable {domain : Small ctx.old} {family : Small domain.family.total}
  {head : Derivation ctx.old domain} (tail : Derivation domain.family.total family)
  (lhs : SurfaceAt ctx.source head)
  (iso : FibrantIso outer.type (family.reindex lhs.member.member))

def pairReading : SurfaceReading ctx.source :=
  .ofDecorated (.pair tail lhs.term (.convert (.pull tail lhs.member.member) iso outer.term))

/-- Follow the exact specialization of a pair-right congruence, including both
    the chosen conversion and the local comparison to the moved dependent fibre. -/
def underPair (rest : Plan ctx outer) : Plan ctx (pairReading tail lhs iso) := by
  refine ⟨rest.inner, rest.receipt, through rest.frame ?_⟩
  rw [specialize_proof, specialize_proof]
  exact through
    (specializeConvert ctx.target ctx.geometry.map (.pull tail lhs.member.member) iso outer.term.read)
    (specializePairRight ctx.target ctx.geometry.map tail lhs.term.read
      (.convert (.pull tail lhs.member.member) iso outer.term.read))

variable (plan : Plan ctx outer)

private def alignedTarget :
    {after : NativeJudgement true ctx.target (specialize ctx plan.inner).member //
      Rebuilt.repairRoots.moves (specialize ctx plan.inner).proof after} := by
  have replay : OrdinarySpecializationReplay (specialize ctx plan.inner)
      (plan.receipt.target.structuralSpecialization ctx.target ctx.geometry.map) :=
    .afterCut ctx.geometry.code plan.receipt.beta
  generalize plan.receipt.target.structuralSpecialization ctx.target ctx.geometry.map = next at replay
  obtain ⟨T, v, proof⟩ := next
  have fields := InferredMember.mk.inj replay.preserves_inferredMember
  have types : (specialize ctx plan.inner).type = T := fields.1
  subst T
  have members : (specialize ctx plan.inner).member = v := eq_of_heq fields.2.1
  subst v
  exact ⟨proof, .inl (.inr replay)⟩

/-- The same leaf is located beneath every enclosing specialized pair. -/
def occurrence : Located replayRoot (specialize ctx outer).proof :=
  ⟨ctx.new, ctx.m, ctx.target, (specialize ctx plan.inner).type, (specialize ctx plan.inner).member,
    (specialize ctx plan.inner).proof, ⟨plan.alignedTarget.val, plan.alignedTarget.property⟩, plan.frame⟩

def reduct : NativeCutProof ctx.target := pack (plan.frame.rebuild plan.alignedTarget.val)

theorem contextual_step : Integrated.Exact (specialize ctx outer) plan.reduct := by
  apply Integrated.exact_iff_compatible.mpr
  exact .atProof (plan.occurrence.applyRoot
    (.inl (.inr (.inl (.inr plan.alignedTarget.property)))))

def source (outer : SurfaceReading ctx.source) : NativeCutProof ctx.target :=
  (ofReading outer).underSubstitution ctx.target ctx.geometry.code

theorem schedule : ReductionPath Integrated.Exact (source outer) plan.reduct := by
  have structural : ReductionPath Step (source outer) (specialize ctx outer) :=
    (ofReading outer).structuralSpecialization_reaches ctx.target ctx.geometry.code
  exact (structural.lift id (fun step => .single (.inl (.inl (.inl step))))).trans (.single plan.contextual_step)

theorem reads : plan.reduct.inferredMember = (source outer).inferredMember :=
  (Integrated.trace_reads plan.schedule).symm

end Plan

private structure VisibleSum {c : Presheaf.{0}} (reading : Lexical.TypeReading c) where
  domain : Small c
  family : Small domain.family.total
  head : Derivation c domain
  tail : Derivation domain.family.total family
  reads : reading.expected = ⟨domain.sigma family, .sigma head tail⟩

private def visibleSum {c : Presheaf.{0}} : (reading : Lexical.TypeReading c) → Option (VisibleSum reading)
  | ⟨⟨_, .sigma head tail⟩, _⟩ => some ⟨_, _, head, tail, rfl⟩
  | _ => none

section Source

variable (host : Host) (recognizer : Recognizer) {names : Names} (resolve : Resolver names)
  (ctx : SubstitutionContext)

structure Checked (body : Source .synth ctx.n ctx.source.dimensionCount) where
  reading : SurfaceReading ctx.source
  derives : Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading
  plan : Plan ctx reading

private theorem derivePair {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {left : Source .check ctx.n ctx.source.dimensionCount}
    {right : Source .synth ctx.n ctx.source.dimensionCount}
    (reading : Lexical.TypeReading ctx.old) (selected : VisibleSum reading)
    (lhs : SurfaceAt ctx.source selected.head) (rhs : SurfaceReading ctx.source)
    (iso : FibrantIso rhs.type (selected.family.reindex lhs.member.member))
    (typeAt : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation) reading)
    (leftAt : Derives host recognizer (_decls := ctx.sourceDecls) left (.check ⟨⟨_, selected.head⟩, none⟩) lhs)
    (rightAt : Derives host recognizer (_decls := ctx.sourceDecls) right .synth rhs)
    (chosen : host.lexical.conversions.query rhs.formation (.pull selected.tail lhs.member.member) = some iso) :
    Derives host recognizer (_decls := ctx.sourceDecls) (.ascribe type (.pair left (.convert right))) .synth
      (Plan.pairReading selected.tail lhs iso) := by
  obtain ⟨⟨total, original⟩, metadata⟩ := reading
  obtain ⟨domain, family, head, tail, fits⟩ := selected
  change ExpectedType.mk total original = ⟨domain.sigma family, .sigma head tail⟩ at fits
  have totalEq := (ExpectedType.mk.inj fits).1
  subst total
  have originalEq := eq_of_heq (ExpectedType.mk.inj fits).2
  subst original
  let goal : Lexical.TypeReading ctx.old := ⟨⟨domain.sigma family, .sigma head tail⟩, metadata⟩
  let checked : SurfaceAt ctx.source (.pull tail lhs.member.member) :=
    ⟨DependentPiSigma.convert iso rhs.member, .convert (.pull tail lhs.member.member) iso rhs.term, rfl⟩
  have offered : rhs.coerce host.lexical.conversions (.pull tail lhs.member.member) = some checked :=
    (rhs.coerce_exact _ _ _).mpr ⟨iso, chosen, rfl⟩
  exact Derives.ascribe typeAt
    (Derives.pair (goal := goal) (site := Lexical.IntroductionSite.direct) rfl leftAt (.convert rightAt offered))

/-- Check the original spine, reusing ordinary exposure at the leaf and the
    exact chosen typed conversion at every dependent right field. -/
def read : {body : Source .synth ctx.n ctx.source.dimensionCount} → Spine body →
    Option (Checked host recognizer ctx body)
  | _, .leaf body =>
    match actual : run host recognizer ctx.source ctx.sourceDecls body .synth with
    | none => none
    | some reading => (readReceipt resolve (ofReading reading)).map fun receipt =>
      ⟨reading, (run_iff host recognizer body .synth reading).mp actual, Plan.atLeaf receipt⟩
  | _, .pair type left rest =>
    match read rest with
    | none => none
    | some inner =>
      match formed : run host recognizer ctx.source ctx.sourceDecls type (.russell .formation) with
      | none => none
      | some reading =>
        match visibleSum reading with
        | none => none
        | some selected =>
          match checked : run host recognizer ctx.source ctx.sourceDecls left (.check ⟨⟨_, selected.head⟩, none⟩) with
          | none => none
          | some lhs =>
            match offered : host.lexical.conversions.query inner.reading.formation (.pull selected.tail lhs.member.member) with
            | none => none
            | some iso =>
              some ⟨Plan.pairReading selected.tail lhs iso,
                derivePair host recognizer ctx reading selected lhs inner.reading iso
                  ((run_iff host recognizer type (.russell .formation) reading).mp formed)
                  ((run_iff host recognizer left (.check ⟨⟨_, selected.head⟩, none⟩) lhs).mp checked)
                  inner.derives offered,
                Plan.underPair selected.tail lhs iso inner.plan⟩
termination_by structural _ spine => spine


private theorem receipt_available {body : Source .synth ctx.n ctx.source.dimensionCount}
    {reading : SurfaceReading ctx.source}
    (derives : Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading)
    (complete : resolve.Complete)
    (registered : WrittenOrdinaryStrategy.Registered host recognizer names
      (.raw body : Written ctx.source ctx.sourceDecls .synth)) :
    ∃ receipt, readReceipt resolve (ofReading reading) = some receipt := by
  obtain ⟨earlier, planned⟩ :=
    WrittenOrdinaryStrategy.registered_available resolve host recognizer complete registered
  have checked : NativeTerms.compile host recognizer (.raw body : Written ctx.source ctx.sourceDecls .synth) =
      some (ofReading reading) := by
    rw [NativeTerms.compile, (run_iff host recognizer body .synth reading).mpr derives]
    rfl
  change ((NativeTerms.compile host recognizer (.raw body : Written ctx.source ctx.sourceDecls .synth)).bind
    fun proof => (readReceipt resolve proof).map fun receipt =>
      (⟨_, _, ctx.source, proof, receipt, WrittenOrdinaryStrategy.Chain.done ctx.source⟩ :
        WrittenOrdinaryStrategy.Plan ctx.source)) = some earlier at planned
  rw [checked, Option.bind_some] at planned
  obtain ⟨receipt, got, _⟩ := Option.map_eq_some_iff.mp planned
  exact ⟨receipt, got⟩

/-- Source coverage uses ordinary registration at the bottom, exact formation
    and left checking, and the existing lexical conversion query at each level. -/
inductive Covers : {body : Source .synth ctx.n ctx.source.dimensionCount} →
    Spine body → SurfaceReading ctx.source → Prop where
  | leaf {body : Source .synth ctx.n ctx.source.dimensionCount} {reading : SurfaceReading ctx.source}
      (derives : Derives host recognizer (_decls := ctx.sourceDecls) body .synth reading)
      (registered : WrittenOrdinaryStrategy.Registered host recognizer names
        (.raw body : Written ctx.source ctx.sourceDecls .synth)) :
      Covers (.leaf body) reading
  | pair {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
      {left : Source .check ctx.n ctx.source.dimensionCount} {right : Source .synth ctx.n ctx.source.dimensionCount}
      {domain : Small ctx.old} {family : Small domain.family.total}
      {head : Derivation ctx.old domain} {tail : Derivation domain.family.total family}
      {metadata : Option (ExpectedType.StandardPathHead ⟨domain.sigma family, .sigma head tail⟩)}
      {lhs : SurfaceAt ctx.source head} {rhs : SurfaceReading ctx.source}
      {iso : FibrantIso rhs.type (family.reindex lhs.member.member)} {rest : Spine right}
      (formed : Derives host recognizer (_decls := ctx.sourceDecls) type (.russell .formation)
        ⟨⟨domain.sigma family, .sigma head tail⟩, metadata⟩)
      (checked : Derives host recognizer (_decls := ctx.sourceDecls) left (.check ⟨⟨_, head⟩, none⟩) lhs)
      (inner : Covers rest rhs)
      (offered : host.lexical.conversions.query rhs.formation (.pull tail lhs.member.member) = some iso) :
      Covers (.pair type left rest) (Plan.pairReading tail lhs iso)

private def writtenLeaf {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
    {decls : VariableDeclarations scope} : Written scope decls .synth → Prop
  | .raw body => Spine.parse body = .leaf body
  | _ => True

private theorem registered_leaf {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
    {decls : VariableDeclarations scope} {term : Written scope decls .synth}
    (registered : WrittenOrdinaryStrategy.Registered host recognizer names term) : writtenLeaf term := by
  cases registered with
  | lambda => simp only [writtenLeaf, Spine.parse]
  | first => simp only [writtenLeaf, Spine.parse]
  | second => simp only [writtenLeaf, Spine.parse]
  | cut => trivial

/-- The parser recovers the same spine from raw syntax on the independently
    generated coverage class. Every registered leaf is a literal principal
    application or projection, so no covered constructor is skipped. -/
theorem Covers.parsed {body : Source .synth ctx.n ctx.source.dimensionCount} {chosen : Spine body}
    {reading : SurfaceReading ctx.source} (covered : Covers host recognizer (names := names) ctx chosen reading) :
    Spine.parse body = chosen := by
  induction covered with
  | leaf _ registered => exact registered_leaf host recognizer registered
  | pair _ _ _ _ ih => rw [Spine.parse, ih]

theorem read_complete (complete : resolve.Complete)
    {body : Source .synth ctx.n ctx.source.dimensionCount} {chosen : Spine body}
    {reading : SurfaceReading ctx.source} (covered : Covers host recognizer (names := names) ctx chosen reading) :
    ∃ result, read host recognizer resolve ctx chosen = some result ∧ result.reading = reading := by
  induction covered with
  | @leaf body reading derives registered =>
    obtain ⟨receipt, received⟩ := receipt_available host recognizer resolve ctx derives complete registered
    have actual := (run_iff host recognizer body .synth reading).mpr derives
    refine ⟨⟨reading, derives, Plan.atLeaf receipt⟩, ?_, rfl⟩
    simp only [read]
    split
    · rename_i absent
      rw [actual] at absent
      contradiction
    · rename_i other accepted
      have same := Option.some.inj (accepted.symm.trans actual)
      subst other
      rw [received]
      rfl
  | @pair type left right domain family head tail metadata lhs rhs iso rest formed checked _ offered ih =>
    obtain ⟨⟨reading, derives, plan⟩, received, same⟩ := ih
    change reading = rhs at same
    subst reading
    have typeAt := (run_iff host recognizer type (.russell .formation)
      ⟨⟨domain.sigma family, .sigma head tail⟩, metadata⟩).mpr formed
    have leftAt := (run_iff host recognizer left (.check ⟨⟨_, head⟩, none⟩) lhs).mpr checked
    have pairAt := derivePair host recognizer ctx _ ⟨domain, family, head, tail, rfl⟩
      lhs rhs iso formed checked derives offered
    refine ⟨⟨_, pairAt, Plan.underPair tail lhs iso plan⟩, ?_, rfl⟩
    simp only [read, received]
    split
    · rename_i absent
      rw [typeAt] at absent
      contradiction
    · rename_i selected accepted
      have same := Option.some.inj (accepted.symm.trans typeAt)
      subst selected
      dsimp only [visibleSum]
      split
      · rename_i absent
        rw [leftAt] at absent
        contradiction
      · rename_i other accepted
        have same := Option.some.inj (accepted.symm.trans leftAt)
        subst other
        split
        · rename_i absent
          rw [offered] at absent
          contradiction
        · rename_i other accepted
          have same := Option.some.inj (accepted.symm.trans offered)
          subst other
          rfl

abbrev written (body : Source .synth ctx.n ctx.source.dimensionCount) :
    Written ctx.target ctx.targetDecls .synth :=
  .cut ctx (goal := .synth) (.raw body)

def Checked.prefix {body : Source .synth ctx.n ctx.source.dimensionCount}
    (packet : Checked host recognizer ctx body) :
    NativeTerms.CompiledPrefix host recognizer (written ctx body) :=
  ⟨Plan.source packet.reading, packet.plan.reduct, by
    simp only [NativeTerms.compile,
      (run_iff host recognizer body .synth packet.reading).mpr packet.derives,
      Option.bind_some, NativeTerms.termReading, Option.map_some, Plan.source],
    packet.plan.schedule⟩

def readPrefix {body : Source .synth ctx.n ctx.source.dimensionCount} (spine : Spine body) :
    Option (NativeTerms.CompiledPrefix host recognizer (written ctx body)) :=
  (read host recognizer resolve ctx spine).map (Checked.prefix host recognizer ctx)

/-- The automatic cut reader parses all successive right fields of the original
    source, and exports a prefix for that very mixed cut. -/
def readCut (type : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (left : Source .check ctx.n ctx.source.dimensionCount)
    (right : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (NativeTerms.CompiledPrefix host recognizer (OrdinaryRightFibreReplay.writtenCut ctx type left right)) :=
  readPrefix host recognizer resolve ctx (.pair type left (.parse right))

theorem readCut_complete (complete : resolve.Complete)
    {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {left : Source .check ctx.n ctx.source.dimensionCount}
    {right : Source .synth ctx.n ctx.source.dimensionCount}
    {reading : SurfaceReading ctx.source}
    (covered : Covers host recognizer (names := names) ctx (.pair type left (.parse right)) reading) :
    ∃ start, readCut host recognizer resolve ctx type left right = some start := by
  obtain ⟨checked, actual, _⟩ := read_complete host recognizer resolve ctx complete covered
  refine ⟨checked.prefix, ?_⟩
  unfold readCut readPrefix
  rw [actual]
  rfl

/-- Coverage may be established before running the parser. The automatic
    shared-prefix entry still succeeds for the entire original written cut. -/
theorem readCut_of_covered (complete : resolve.Complete)
    {type : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {left : Source .check ctx.n ctx.source.dimensionCount}
    {right : Source .synth ctx.n ctx.source.dimensionCount} {rest : Spine right}
    {reading : SurfaceReading ctx.source}
    (covered : Covers host recognizer (names := names) ctx (.pair type left rest) reading) :
    ∃ start, readCut host recognizer resolve ctx type left right = some start := by
  apply readCut_complete host recognizer resolve ctx complete (reading := reading)
  have same := covered.parsed
  rw [Spine.parse] at same
  exact same.symm ▸ covered

end Source

end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.OrdinaryRightFibreSpines
