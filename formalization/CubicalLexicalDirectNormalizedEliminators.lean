import CubicalLexicalDirectMixedConversion
import CubicalLexicalDirectCheckedAnnotations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (GluePremises)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- An independent recheck of a replacement operand and its actual
conversion at one demanded formation. Only the converted section is
compared with the original, so literal raw formations may change. -/
structure ConvertedNormalizedOperand (host : Host) (written : CutSource scope decls)
    {type : Small context} (form : Derivation context type) (expected : Section type) where
  read : SurfaceReading scope
  accepted : Derives host written read
  conversion : FibrantIso read.type type
  offered : host.lexical.conversions.query read.formation form = some conversion
  computes : convert conversion read.member = expected

namespace ConvertedNormalizedOperand

variable {written : CutSource scope decls} {type : Small context}
variable {form : Derivation context type} {expected : Section type}

def checked (operand : ConvertedNormalizedOperand host written form expected) : SurfaceAt scope form :=
  ⟨_, .convert form operand.conversion operand.read.term, rfl⟩

theorem selects (operand : ConvertedNormalizedOperand host written form expected) :
    operand.read.coerce host.lexical.conversions form = some operand.checked :=
  (operand.read.coerce_exact host.lexical.conversions form _).mpr ⟨operand.conversion, operand.offered, rfl⟩

theorem member_eq (operand : ConvertedNormalizedOperand host written form expected) :
    operand.checked.member = expected :=
  operand.computes

/-- A rechecked replacement can reuse a conversion by retargeting
its source type, when the actual query returns that retargeting.
No agreement of the old and new raw formation trees is needed. -/
def retype {oldHost : Host} {old : CutSource scope decls}
    (original : ConvertedNormalizedOperand oldHost old form expected)
    {newRead : SurfaceReading scope} (accepted : Derives host written newRead)
    (typeEq : original.read.type = newRead.type)
    (rawMember : (typeEq ▸ original.read.member : Section newRead.type) = newRead.member)
    (offered : host.lexical.conversions.query newRead.formation form = some
      (typeEq ▸ original.conversion : FibrantIso newRead.type type)) :
    ConvertedNormalizedOperand host written form expected := by
  have transported {before after : Small context} (same : before = after) (prior : FibrantIso before type)
      (old : Section before) (new : Section after) (members : (same ▸ old : Section after) = new) :
      convert (same ▸ prior : FibrantIso after type) new = convert prior old := by
    subst after
    subst new
    rfl
  exact ⟨newRead, accepted, typeEq ▸ original.conversion, offered,
    (transported typeEq original.conversion original.read.member newRead.member rawMember).trans original.computes⟩

end ConvertedNormalizedOperand

private theorem observe_of_accepted {written : CutSource scope decls} {read : SurfaceReading scope}
    (checked : Derives host written read) : observe host written = some read.inferredMember := by
  rw [← observe_exact, checked.accepts]
  rfl

/-- Rebuilding one principal root after normalizing its written
annotations gives an actual principal step and preserves its exact
source observation. -/
structure NormalizedPrincipal (host : Host) (before after : CutSource scope decls) : Prop where
  original : PrincipalRoot host before after
  normalized : PrincipalRoot host before.normalizeAnnotations after.normalizeAnnotations
  sourceRead : observe host before.normalizeAnnotations = observe host before

theorem NormalizedPrincipal.targetRead {before after : CutSource scope decls}
    (built : NormalizedPrincipal host before after) :
    observe host after.normalizeAnnotations = observe host after :=
  built.normalized.toEquality.observe_eq.symm.trans (built.sourceRead.trans built.original.toEquality.observe_eq)

theorem NormalizedPrincipal.projects {before after : CutSource scope decls}
    (built : NormalizedPrincipal host before after) :
    ContextStep (canonicalSourceRules host) before.normalizeAnnotations after.normalizeAnnotations :=
  .root (canonicalSourceRules_includesPrincipal host built.normalized)

/-- A nontrivial normalized type continuation can preserve its
literal goal. For primitive code syntax, the inner code round trip
does not change the actual reading used by the outer decode. -/
theorem normalize_literalDecodedContinuation {code : Expr .code count scope.dimensionCount}
    (primitive : PrimitiveCode code) {reading : Lexical.TypeReading context}
    (old : Forms host scope decls (.decode (.quote (.decode code))) reading) :
    Forms host scope decls (UniverseReduction.normalize (.decode (.quote (.decode code)))) reading := by
  have normalized : UniverseReduction.normalize (.decode (.quote (.decode code))) = .decode code := by
    cases primitive <;> rfl
  have sameReading : infer host scope decls (.decode (.quote (.decode code))) = infer host scope decls (.decode code) := by
    rw [infer.eq_8 host scope decls (.quote (.decode code)), infer.eq_8 host scope decls code,
      primitive_quoteDecode_infer host decls primitive]
  rw [normalized]
  exact (infer_iff host scope decls _ reading).mp (sameReading.symm.trans old.accepts)

section Pair

variable {domain : Small context} {family : Small domain.family.total}
variable {head : Derivation context domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}

structure NormalizedPair (before : PairPremises host head tail lhs rhs) where
  after : PairPremises host head tail lhs.normalizeAnnotations rhs.normalizeAnnotations
  selectedLeft : after.left.member = before.left.member
  firstRead : after.firstReadingOfPair.inferredMember = before.firstReadingOfPair.inferredMember
  secondRead : after.secondReadingOfPair.inferredMember = before.secondReadingOfPair.inferredMember

/-- Recheck the right operand at the pullback along the actual
converted first section. The section equality transports the
dependent index before the two checked operands are reassembled. -/
def PairPremises.normalizeOperands (before : PairPremises host head tail lhs rhs)
    (left : ConvertedNormalizedOperand host lhs.normalizeAnnotations head before.left.member)
    (right : ConvertedNormalizedOperand host rhs.normalizeAnnotations (.pull tail before.left.member.member)
      before.right.member) : NormalizedPair before := by
  have leftAt := left.selects
  have agrees := left.member_eq
  generalize left.checked = actual at leftAt agrees
  rcases actual with ⟨member, term, shape⟩
  change member = before.left.member at agrees
  subst member
  let pair : PairPremises host head tail lhs.normalizeAnnotations rhs.normalizeAnnotations :=
    ⟨left.read, right.read, ⟨before.left.member, term, shape⟩, right.checked,
      left.accepted, leftAt, right.accepted, right.selects⟩
  refine ⟨pair, rfl, pair.first_exact_reading.trans before.first_exact_reading.symm, ?_⟩
  exact pair.second_exact_reading.trans ((congrArg
    (fun member => InferredMember.mk _ member (.pull tail before.left.member.member)) right.member_eq).trans
      before.second_exact_reading.symm)

theorem PairPremises.normalized_first (before : PairPremises host head tail lhs rhs)
    (rebuilt : NormalizedPair before)
    {written : Expr .formation count scope.dimensionCount}
    {oldMetadata nextMetadata : Option (ExpectedType.StandardPathHead ⟨domain, head⟩)}
    (sourceType : Forms host scope decls written ⟨⟨domain, head⟩, oldMetadata⟩)
    (normalType : Forms host scope decls (UniverseReduction.normalize written) ⟨⟨domain, head⟩, nextMetadata⟩) :
    NormalizedPrincipal host (.first (.pair head tail lhs rhs)) (.ascribeBuilt written lhs) := by
  refine ⟨.first before sourceType, .first rebuilt.after normalType, ?_⟩
  exact (observe_of_accepted rebuilt.after.derivesFirst).trans
    ((congrArg some rebuilt.firstRead).trans (observe_of_accepted before.derivesFirst).symm)

private theorem retargetFiberFormation {left next : Section domain} (members : left = next)
    {written : Expr .formation count scope.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨_, .pull tail left.member⟩)}
    (atType : Forms host scope decls written ⟨⟨_, .pull tail left.member⟩, metadata⟩) :
    ∃ nextMetadata, Forms host scope decls written ⟨⟨_, .pull tail next.member⟩, nextMetadata⟩ := by
  subst next
  exact ⟨metadata, atType⟩

/-- The independently checked normalized continuation presents the
same literal fibre, determined by the first converted member. The
replayed root and its compiler output retain that exact fibre. -/
theorem PairPremises.normalized_second (before : PairPremises host head tail lhs rhs)
    (rebuilt : NormalizedPair before)
    {written : Expr .formation count scope.dimensionCount}
    {oldMetadata nextMetadata : Option (ExpectedType.StandardPathHead ⟨_, .pull tail before.left.member.member⟩)}
    (sourceType : Forms host scope decls written ⟨⟨_, .pull tail before.left.member.member⟩, oldMetadata⟩)
    (normalType : Forms host scope decls (UniverseReduction.normalize written)
      ⟨⟨_, .pull tail before.left.member.member⟩, nextMetadata⟩) :
    NormalizedPrincipal host (.second (.pair head tail lhs rhs)) (.ascribeBuilt written rhs) := by
  obtain ⟨_, actualType⟩ := retargetFiberFormation rebuilt.selectedLeft.symm normalType
  refine ⟨.second before sourceType, .second rebuilt.after actualType, ?_⟩
  exact (observe_of_accepted rebuilt.after.derivesSecond).trans
    ((congrArg some rebuilt.secondRead).trans (observe_of_accepted before.derivesSecond).symm)

end Pair

section Glue

variable {formed : DependentGlue.Formation context}
variable {base : CutSource scope decls}
variable {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
variable {rawBase : SurfaceReading scope} {rawPart : SurfaceReading (.face scope formed.input.face)}

/-- The two normalized operands recheck through the precise original
requested conversions. Replaying the offered boundary test uses
the same converted whole and partial sections. -/
def normalizeGluePremises (before : GluePremises host.lexical formed rawBase rawPart)
    (whole : ConvertedNormalizedOperand host base.normalizeAnnotations formed.base before.whole.member)
    (localPiece : ConvertedNormalizedOperand host part.normalizeAnnotations formed.part before.localPart.member) :
    GluePremises host.lexical formed whole.read localPiece.read where
  whole := whole.checked
  localPart := localPiece.checked
  baseChecked := whole.selects
  partChecked := localPiece.selects
  boundary := before.boundary
  offered := before.offered
  fits := by
    rw [whole.member_eq, localPiece.member_eq]
    exact before.fits

theorem normalizedGlue_read (before : GluePremises host.lexical formed rawBase rawPart)
    (whole : ConvertedNormalizedOperand host base.normalizeAnnotations formed.base before.whole.member)
    (localPiece : ConvertedNormalizedOperand host part.normalizeAnnotations formed.part before.localPart.member) :
    (normalizeGluePremises before whole localPiece).unglued.inferredMember = before.unglued.inferredMember := by
  rw [(normalizeGluePremises before whole localPiece).unglue_reading, before.unglue_reading]
  exact congrArg (fun member => InferredMember.mk formed.input.base member formed.base) whole.member_eq

theorem normalized_unglue (before : GluePremises host.lexical formed rawBase rawPart)
    (baseAt : Derives host base rawBase) (partAt : Derives host part rawPart)
    (whole : ConvertedNormalizedOperand host base.normalizeAnnotations formed.base before.whole.member)
    (localPiece : ConvertedNormalizedOperand host part.normalizeAnnotations formed.part before.localPart.member)
    {written : Expr .formation count scope.dimensionCount}
    {oldMetadata nextMetadata : Option (ExpectedType.StandardPathHead ⟨formed.input.base, formed.base⟩)}
    (sourceType : Forms host scope decls written ⟨⟨formed.input.base, formed.base⟩, oldMetadata⟩)
    (normalType : Forms host scope decls (UniverseReduction.normalize written)
      ⟨⟨formed.input.base, formed.base⟩, nextMetadata⟩) :
    NormalizedPrincipal host (.unglue (.glue formed base part)) (.ascribeBuilt written base) := by
  let next := normalizeGluePremises before whole localPiece
  refine ⟨.unglue before sourceType baseAt partAt, .unglue next normalType whole.accepted localPiece.accepted, ?_⟩
  have checked : Derives host (.unglue (.glue formed base.normalizeAnnotations part.normalizeAnnotations)) next.unglued :=
    .unglue (.glue whole.accepted localPiece.accepted next) next.unglue_selected
  have original : Derives host (.unglue (.glue formed base part)) before.unglued :=
    .unglue (.glue baseAt partAt before) before.unglue_selected
  exact (observe_of_accepted checked).trans
    ((congrArg some (normalizedGlue_read before whole localPiece)).trans (observe_of_accepted original).symm)

/-- Identity unglue needs the bare base to still carry the demanded
literal formation. Agreement only after a nonidentity conversion
does not justify returning the bare source term. -/
structure BareNormalizedOperand (host : Host) (written : CutSource scope decls)
    {type : Small context} (form : Derivation context type) (expected : Section type) where
  checked : SurfaceAt scope form
  accepted : Derives host written (.ofDecorated checked.term)
  identity : host.lexical.conversions.query checked.term.read.formation form = some (FibrantIso.identity type)
  member_eq : checked.member = expected

def BareNormalizedOperand.asConverted {written : CutSource scope decls} {type : Small context}
    {form : Derivation context type} {expected : Section type}
    (operand : BareNormalizedOperand host written form expected) : ConvertedNormalizedOperand host written form expected := by
  refine ⟨.ofDecorated operand.checked.term, operand.accepted, FibrantIso.identity type, operand.identity, ?_⟩
  have unchanged : convert (FibrantIso.identity type) operand.checked.member = operand.checked.member :=
    section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)
  exact unchanged.trans operand.member_eq

theorem normalized_unglueIdentity {literal : SurfaceAt scope formed.base}
    (before : GluePremises host.lexical formed (.ofDecorated literal.term) rawPart)
    (baseAt : Derives host base (.ofDecorated literal.term)) (partAt : Derives host part rawPart)
    (identity : host.lexical.conversions.query literal.term.read.formation formed.base =
      some (FibrantIso.identity formed.input.base))
    (whole : BareNormalizedOperand host base.normalizeAnnotations formed.base before.whole.member)
    (localPiece : ConvertedNormalizedOperand host part.normalizeAnnotations formed.part before.localPart.member) :
    NormalizedPrincipal host (.unglue (.glue formed base part)) base := by
  let next := normalizeGluePremises before whole.asConverted localPiece
  refine ⟨.unglueIdentity before baseAt partAt identity,
    .unglueIdentity next whole.accepted localPiece.accepted whole.identity, ?_⟩
  have checked : Derives host (.unglue (.glue formed base.normalizeAnnotations part.normalizeAnnotations)) next.unglued :=
    .unglue (.glue whole.accepted localPiece.accepted next) next.unglue_selected
  have original : Derives host (.unglue (.glue formed base part)) before.unglued :=
    .unglue (.glue baseAt partAt before) before.unglue_selected
  exact (observe_of_accepted checked).trans
    ((congrArg some (normalizedGlue_read before whole.asConverted localPiece)).trans (observe_of_accepted original).symm)

end Glue

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
