import CubicalLexicalDirectUniverse
import CubicalParallelBeta

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.UniverseReduction

open SimpleFunctions (ReductionPath)
open BoundSides (Dimension)

/-- Contract either written round trip anywhere in the type or code
expression. Terms occurring as payloads keep their own syntax. -/
inductive Step : {kind : Kind} → {n d : Nat} → Expr kind n d → Expr kind n d → Prop
  | decodeQuote (type : Expr .formation n d) : Step (.decode (.quote type)) type
  | quoteDecode (code : Expr .code n d) : Step (.quote (.decode code)) code
  | piDomain {first next : Expr kind n d} (tail : Expr kind (n + 1) d) :
      Step first next → Step (.pi first tail) (.pi next tail)
  | piCodomain (head : Expr kind n d) {first next : Expr kind (n + 1) d} :
      Step first next → Step (.pi head first) (.pi head next)
  | sigmaDomain {first next : Expr kind n d} (tail : Expr kind (n + 1) d) :
      Step first next → Step (.sigma first tail) (.sigma next tail)
  | sigmaCodomain (head : Expr kind n d) {first next : Expr kind (n + 1) d} :
      Step first next → Step (.sigma head first) (.sigma head next)
  | pathFamily {first next : Expr kind n (d + 1)} (lower upper : LexicalTerm n d) :
      Step first next → Step (.path first lower upper) (.path next lower upper)
  | underQuote {first next : Expr .formation n d} : Step first next → Step (.quote first) (.quote next)
  | underDecode {first next : Expr .code n d} : Step first next → Step (.decode first) (.decode next)
  | glueBase {first next : Expr .formation n d} (guard : Dimension d) (part : Expr .formation n d)
      (forward : LexicalTerm n d) (extension : Nat) :
      Step first next → Step (.glue guard first part forward extension) (.glue guard next part forward extension)
  | gluePart {first next : Expr .formation n d} (guard : Dimension d) (base : Expr .formation n d)
      (forward : LexicalTerm n d) (extension : Nat) :
      Step first next → Step (.glue guard base first forward extension) (.glue guard base next forward extension)

abbrev Steps {kind : Kind} {n d : Nat} := ReductionPath (Step (kind := kind) (n := n) (d := d))

def Normal (written : Expr kind n d) : Prop := ∀ next, ¬ Step written next

theorem Step.decreases {first next : Expr kind n d} (move : Step first next) : next.weight < first.weight := by
  induction move <;> simp only [Expr.weight] at * <;> omega

theorem wellFounded (kind : Kind) (n d : Nat) : WellFounded (fun next first : Expr kind n d => Step first next) :=
  Subrelation.wf (fun move => Step.decreases move) (measure (Expr.weight : Expr kind n d → Nat)).wf

/-- Use a quotation constructor only when it does not form a written
round trip at the root. -/
def smartQuote : Expr .formation n d → Expr .code n d
  | .decode code => code
  | type => .quote type

/-- Use a decoding constructor only when it does not form a written
round trip at the root. -/
def smartDecode : Expr .code n d → Expr .formation n d
  | .quote type => type
  | code => .decode code

/-- Normalize the type and code children recursively and cancel any
written round trip exposed at the root of the result. -/
def normalize : Expr kind n d → Expr kind n d
  | .name label => .name label
  | .pi domain codomain => .pi (normalize domain) (normalize codomain)
  | .sigma domain codomain => .sigma (normalize domain) (normalize codomain)
  | .path family lower upper => .path (normalize family) lower upper
  | .observe term meaning => .observe term meaning
  | .quote type => smartQuote (normalize type)
  | .decode code => smartDecode (normalize code)
  | .glue guard base part forward extension => .glue guard (normalize base) (normalize part) forward extension

private theorem normal_pi {domain : Expr kind n d} {tail : Expr kind (n + 1) d}
    (headNormal : Normal domain) (tailNormal : Normal tail) : Normal (.pi domain tail) := by
  intro _ move
  cases move with
  | piDomain _ move => exact headNormal _ move
  | piCodomain _ move => exact tailNormal _ move

private theorem normal_sigma {domain : Expr kind n d} {tail : Expr kind (n + 1) d}
    (headNormal : Normal domain) (tailNormal : Normal tail) : Normal (.sigma domain tail) := by
  intro _ move
  cases move with
  | sigmaDomain _ move => exact headNormal _ move
  | sigmaCodomain _ move => exact tailNormal _ move

private theorem normal_path {family : Expr kind n (d + 1)} (lower upper : LexicalTerm n d)
    (familyNormal : Normal family) : Normal (.path family lower upper) := by
  intro _ move
  cases move with
  | pathFamily _ _ move => exact familyNormal _ move

private theorem normal_glue {base part : Expr .formation n d} (guard : Dimension d)
    (forward : LexicalTerm n d) (extension : Nat) (baseNormal : Normal base) (partNormal : Normal part) :
    Normal (.glue guard base part forward extension) := by
  intro _ move
  cases move with
  | glueBase _ _ _ _ move => exact baseNormal _ move
  | gluePart _ _ _ _ move => exact partNormal _ move

private theorem normalQuote {type : Expr .formation n d} (ready : Normal type)
    (noDecode : ∀ code : Expr .code n d, type ≠ .decode code) : Normal (.quote type) := by
  intro _ move
  cases move with
  | quoteDecode _ => exact noDecode _ rfl
  | underQuote move => exact ready _ move

private theorem normalDecode {code : Expr .code n d} (ready : Normal code)
    (noQuote : ∀ type : Expr .formation n d, code ≠ .quote type) : Normal (.decode code) := by
  intro _ move
  cases move with
  | decodeQuote _ => exact noQuote _ rfl
  | underDecode move => exact ready _ move

theorem smartQuote_normal {type : Expr .formation n d} (ready : Normal type) : Normal (smartQuote type) := by
  cases type
  case decode code => exact fun _ move => ready _ (.underDecode move)
  all_goals exact normalQuote ready (by intro _ impossible; cases impossible)

theorem smartDecode_normal {code : Expr .code n d} (ready : Normal code) : Normal (smartDecode code) := by
  cases code
  case quote type => exact fun _ move => ready _ (.underQuote move)
  all_goals exact normalDecode ready (by intro _ impossible; cases impossible)

theorem smartDecode_smartQuote {type : Expr .formation n d} (ready : Normal type) : smartDecode (smartQuote type) = type := by
  cases type <;> try rfl
  case decode code =>
    cases code <;> try rfl
    case quote type => exact (ready _ (.decodeQuote type)).elim

theorem smartQuote_smartDecode {code : Expr .code n d} (ready : Normal code) : smartQuote (smartDecode code) = code := by
  cases code <;> try rfl
  case quote type =>
    cases type <;> try rfl
    case decode code => exact (ready _ (.quoteDecode code)).elim

theorem normalize_normal (written : Expr kind n d) : Normal (normalize written) := by
  induction written with
  | name label => intro _ move; cases move
  | pi _ _ head tail => exact normal_pi head tail
  | sigma _ _ head tail => exact normal_sigma head tail
  | path _ lower upper family => exact normal_path lower upper family
  | observe term meaning => intro _ move; cases move
  | quote _ ready => exact smartQuote_normal ready
  | decode _ ready => exact smartDecode_normal ready
  | glue guard _ _ forward extension base part => exact normal_glue guard forward extension base part

private theorem quote_reaches_smart (type : Expr .formation n d) : Steps (.quote type) (smartQuote type) := by
  cases type <;> try exact .refl _
  case decode code => exact .single (.quoteDecode code)

private theorem decode_reaches_smart (code : Expr .code n d) : Steps (.decode code) (smartDecode code) := by
  cases code <;> try exact .refl _
  case quote type => exact .single (.decodeQuote type)

private theorem Steps.inContext {before after : Kind} {n d m e : Nat}
    (plug : Expr before n d → Expr after m e)
    (respects : ∀ {first next}, Step first next → Step (plug first) (plug next))
    {first next : Expr before n d} (path : Steps first next) : Steps (plug first) (plug next) :=
  path.lift plug (fun move => .single (respects move))

/-- Every written expression reaches the result of the recursive
normalizer by the stated compatible contractions. -/
theorem normalize_reaches (written : Expr kind n d) : Steps written (normalize written) := by
  induction written with
  | name label => exact .refl _
  | pi domain codomain first next =>
    exact (Steps.inContext (fun head => .pi head codomain) (Step.piDomain codomain) first).trans
      (Steps.inContext (.pi (normalize domain)) (Step.piCodomain (normalize domain)) next)
  | sigma domain codomain first next =>
    exact (Steps.inContext (fun head => .sigma head codomain) (Step.sigmaDomain codomain) first).trans
      (Steps.inContext (.sigma (normalize domain)) (Step.sigmaCodomain (normalize domain)) next)
  | path family lower upper reduced =>
    exact Steps.inContext (fun line => .path line lower upper) (Step.pathFamily lower upper) reduced
  | observe term meaning => exact .refl _
  | quote type reduced =>
    exact (Steps.inContext .quote Step.underQuote reduced).trans (quote_reaches_smart (normalize type))
  | decode code reduced =>
    exact (Steps.inContext .decode Step.underDecode reduced).trans (decode_reaches_smart (normalize code))
  | glue guard base part forward extension first next =>
    exact (Steps.inContext (fun moved => .glue guard moved part forward extension) (Step.glueBase guard part forward extension) first).trans
      (Steps.inContext (fun moved => .glue guard (normalize base) moved forward extension)
        (Step.gluePart guard (normalize base) forward extension) next)

/-- The normalizer is invariant under either root contraction and under
all compatible descendants. -/
theorem Step.normalize_eq {first next : Expr kind n d} (move : Step first next) : normalize first = normalize next := by
  induction move
  case decodeQuote type => exact smartDecode_smartQuote (normalize_normal type)
  case quoteDecode code => exact smartQuote_smartDecode (normalize_normal code)
  all_goals simp_all only [normalize]

theorem normalize_eq_of_steps {first next : Expr kind n d} (path : Steps first next) : normalize first = normalize next := by
  induction path with
  | refl => rfl
  | more move _ rest => exact move.normalize_eq.trans rest

private theorem Steps.equal_of_normal {first next : Expr kind n d} (path : Steps first next) (ready : Normal first) : next = first := by
  cases path with
  | refl => rfl
  | more move _ => exact (ready _ move).elim

theorem normalize_fixed {written : Expr kind n d} (ready : Normal written) : normalize written = written :=
  Steps.equal_of_normal (normalize_reaches written) ready

theorem normalize_idempotent (written : Expr kind n d) : normalize (normalize written) = normalize written :=
  normalize_fixed (normalize_normal written)

/-- Every fork joins at the literal normal form of the original
written expression. -/
theorem confluent {source first next : Expr kind n d} (left : Steps source first) (right : Steps source next) :
    ∃ common, Steps first common ∧ Steps next common :=
  ⟨normalize source, (normalize_eq_of_steps left).symm ▸ normalize_reaches first,
    (normalize_eq_of_steps right).symm ▸ normalize_reaches next⟩

theorem join_iff_equal_normal {first next : Expr kind n d} :
    (∃ common, Steps first common ∧ Steps next common) ↔ normalize first = normalize next := by
  constructor
  · rintro ⟨_, firstPath, nextPath⟩
    exact (normalize_eq_of_steps firstPath).trans (normalize_eq_of_steps nextPath).symm
  · intro same
    exact ⟨normalize next, same ▸ normalize_reaches first, normalize_reaches next⟩

/-- Both round trips and all expression positions are preserved by
written term and dimension substitution. -/
theorem Step.subst {first next : Expr kind n d} (move : Step first next) (change : LexicalSubstitution n d m e) :
    Step (first.subst change) (next.subst change) := by
  induction move generalizing m e with
  | decodeQuote type => exact .decodeQuote (type.subst change)
  | quoteDecode code => exact .quoteDecode (code.subst change)
  | piDomain tail _ reduced => exact .piDomain (tail.subst change.termBinder) (reduced change)
  | piCodomain head _ reduced => exact .piCodomain (head.subst change) (reduced change.termBinder)
  | sigmaDomain tail _ reduced => exact .sigmaDomain (tail.subst change.termBinder) (reduced change)
  | sigmaCodomain head _ reduced => exact .sigmaCodomain (head.subst change) (reduced change.termBinder)
  | pathFamily lower upper _ reduced => exact .pathFamily (lower.subst change) (upper.subst change) (reduced change.dimensionBinder)
  | underQuote _ reduced => exact .underQuote (reduced change)
  | underDecode _ reduced => exact .underDecode (reduced change)
  | glueBase guard part forward extension _ reduced =>
    exact .glueBase (guard.subst change.dimension) (part.subst change) (forward.subst change) extension (reduced change)
  | gluePart guard base forward extension _ reduced =>
    exact .gluePart (guard.subst change.dimension) (base.subst change) (forward.subst change) extension (reduced change)

theorem Steps.subst {first next : Expr kind n d} (path : Steps first next) (change : LexicalSubstitution n d m e) :
    Steps (first.subst change) (next.subst change) :=
  path.lift (fun written => written.subst change) (fun move => .single (move.subst change))

private theorem smartQuote_subst (type : Expr .formation n d) (change : LexicalSubstitution n d m e) :
    smartQuote (type.subst change) = (smartQuote type).subst change := by cases type <;> rfl

private theorem smartDecode_subst (code : Expr .code n d) (change : LexicalSubstitution n d m e) :
    smartDecode (code.subst change) = (smartDecode code).subst change := by cases code <;> rfl

/-- Written substitutions commute literally with quote/decode
normalization, including substitution under a term or interval binder. -/
theorem normalize_subst (written : Expr kind n d) (change : LexicalSubstitution n d m e) :
    normalize (written.subst change) = (normalize written).subst change := by
  induction written generalizing m e with
  | name _ => rfl
  | pi _ _ head tail => simp only [Expr.subst, normalize, head change, tail change.termBinder]
  | sigma _ _ head tail => simp only [Expr.subst, normalize, head change, tail change.termBinder]
  | path _ _ _ family => simp only [Expr.subst, normalize, family change.dimensionBinder]
  | observe _ _ => rfl
  | quote _ ready => simp only [Expr.subst, normalize, ready change, smartQuote_subst]
  | decode _ ready => simp only [Expr.subst, normalize, ready change, smartDecode_subst]
  | glue _ _ _ _ _ base part => simp only [Expr.subst, normalize, base change, part change]

theorem Normal.subst {written : Expr kind n d} (ready : Normal written) (change : LexicalSubstitution n d m e) :
    Normal (written.subst change) := by
  have same := (normalize_subst written change).trans (congrArg (fun form => form.subst change) (normalize_fixed ready))
  exact same ▸ normalize_normal (written.subst change)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.UniverseReduction
