import CubicalNativeSystemProofTables

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open CheckedTermSystems (face)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {host : Host}

def pack {type : Small c} {value : Section type} (proof : NativeJudgement true scope value) : NativeCutProof scope :=
  ⟨type, value, proof⟩

def convertFormation {prior next : Small c} (same : prior = next) (form : Derivation c next)
    {member : Section prior} (proof : NativeJudgement true scope member) : NativeCutProof scope :=
  let iso : FibrantIso prior next := same ▸ FibrantIso.identity prior
  pack (.convert form iso proof)

/-- Recursive typed source syntax whose exact emitted native proof
is an index. Systems may occur in all proper operands, including
under dependent binders, inside ordered Kan walls, and in other
systems. The table indexes its own actual compiled branch proofs. -/
inductive Term (host : Host) : {c : Presheaf.{0}} → {n : Nat} →
    (scope : Telescope c n) → VariableDeclarations scope → NativeCutProof scope → Type 1
  | written {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (source : CutSource scope decls) (reading : SurfaceReading scope)
      (checked : Derives host source reading) : Term host scope decls (NativeCutProof.ofReading reading)
  | variable {c : Presheaf.{0}} {n : Nat} (scope : Telescope c n) (decls : VariableDeclarations scope)
      (index : Fin n) : Term host scope decls (pack (.variable scope index))
  | cut {old new : Presheaf.{0}} {n k : Nat} {scope : Telescope old n} {decls : VariableDeclarations scope}
      (target : Telescope new k) (declarations : VariableDeclarations target) {change : Map new old}
      (substitution : MixedSubstitution.Code new scope change) {body : NativeCutProof scope}
      (child : Term host scope decls body) :
      Term host target declarations (body.underSubstitution target substitution)
  | lambda {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {domain : Small c} (head : Derivation c domain) {type : Small domain.family.total} {value : Section type}
      {body : NativeJudgement true (.term scope domain) value}
      (child : Term host (.term scope domain) (decls.termExtension head) (pack body)) :
      Term host scope decls (pack (.lambda head body))
  | apply {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {domain : Small c} {family : Small domain.family.total} (tail : Derivation _ family)
      {fn : Section (domain.pi family)} {arg : Section domain}
      {fnProof : NativeJudgement true scope fn} {argProof : NativeJudgement true scope arg}
      (function : Term host scope decls (pack fnProof)) (argument : Term host scope decls (pack argProof)) :
      Term host scope decls (pack (.apply tail fnProof argProof))
  | pair {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {domain : Small c} {family : Small domain.family.total} (tail : Derivation _ family)
      {first : Section domain} {second : Section (family.reindex first.member)}
      {leftProof : NativeJudgement true scope first} {rightProof : NativeJudgement true scope second}
      (left : Term host scope decls (pack leftProof)) (right : Term host scope decls (pack rightProof)) :
      Term host scope decls (pack (.pair tail leftProof rightProof))
  | first {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {domain : Small c} {family : Small domain.family.total} (head : Derivation c domain)
      {value : Section (domain.sigma family)} {proof : NativeJudgement true scope value}
      (argument : Term host scope decls (pack proof)) :
      Term host scope decls (pack (.first head proof))
  | second {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {domain : Small c} {family : Small domain.family.total} (tail : Derivation _ family)
      {value : Section (domain.sigma family)} {proof : NativeJudgement true scope value}
      (argument : Term host scope decls (pack proof)) :
      Term host scope decls (pack (.second tail proof))
  | path {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {ambient : DependentPaths.Ambient c} {value : Section ambient}
      {proof : NativeJudgement true scope.dimension value}
      (body : Term host scope.dimension decls.dimensionExtension (pack proof)) :
      Term host scope decls (pack (.path proof))
  | pathAt {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {ambient : DependentPaths.Ambient c} {value : Section ambient} {ends : DependentPaths.Endpoints ambient}
      {boundary : ∀ side, NativeJudgement true scope (ends side)}
      {proof : NativeJudgement true scope.dimension value}
      (sides : ∀ side, Term host scope decls (pack (boundary side)))
      (body : Term host scope.dimension decls.dimensionExtension (pack proof))
      (fit : DependentPaths.BoundaryMatches value ends) :
      Term host scope decls (pack (.pathAt boundary proof fit))
  | pathApply {c lineContext : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
      {decls : VariableDeclarations scope} {family : Small lineContext} (form : Derivation lineContext family)
      (line : PathLine c family.family.projection) {value : Section (line.fibrant family.kan)}
      {proof : NativeJudgement true scope value} (argument : Term host scope decls (pack proof))
      (position : Map c DependentPaths.Interval) : Term host scope decls (pack (.pathApply form line proof position))
  | kan {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (faces : Fin width → DependentKan.Exterior c) {ambient : DependentPaths.Ambient c}
      (form : Derivation _ ambient) {capValue : Section (ambient.reindex (DependentPaths.endpointSite c false))}
      {wallValues : DependentKan.Sides faces ambient} {capProof : NativeJudgement true scope capValue}
      {wallProofs : ∀ i, NativeJudgement true (.dimension (.face scope (faces i).face)) (wallValues i)}
      (cap : Term host scope decls (pack capProof))
      (walls : ∀ i, Term host (.dimension (.face scope (faces i).face))
        (decls.faceExtension (faces i).face).dimensionExtension (pack (wallProofs i)))
      (valid : DependentKan.Valid faces capValue wallValues) :
      Term host scope decls (pack (.kan faces form capProof wallProofs valid))
  | glue {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (formed : DependentGlue.Formation c) {base : Section formed.input.base} {part : Section formed.input.part}
      {baseProof : NativeJudgement true scope base} {partProof : NativeJudgement true (.face scope formed.input.face) part}
      (whole : Term host scope decls (pack baseProof))
      (localPart : Term host (.face scope formed.input.face) (decls.faceExtension formed.input.face) (pack partProof))
      (fit : DependentGlue.Compatible formed.input base part) :
      Term host scope decls (pack (.glue formed baseProof partProof fit))
  | unglue {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (formed : DependentGlue.Formation c) {member : Section formed.type} {proof : NativeJudgement true scope member}
      (argument : Term host scope decls (pack proof)) : Term host scope decls (pack (.unglue formed proof))
  | russell {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {carrier : Small c} (meaning : Map carrier.family.total russellUniverse.{0})
      {code : Section carrier} {codeProof : NativeJudgement true scope code}
      {value : Section (DependentRussell.selected code meaning)} {valueProof : NativeJudgement true scope value}
      (named : Term host scope decls (pack codeProof)) (body : Term host scope decls (pack valueProof)) :
      Term host scope decls (pack (.russell meaning codeProof valueProof))
  | convert {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {prior next : CheckedFormedSystems.Formation host scope decls}
      (equation : CheckedFormedSystems.Conversion host prior next)
      {member : Section prior.type} {proof : NativeJudgement true scope member}
      (child : Term host scope decls (pack proof)) :
      Term host scope decls (convertFormation equation.type_eq next.reading.expected.form proof)
  | present {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {prior next : Small c} (form : Derivation c next) (comparison : Comparison prior next (Map.identityMap c))
      {member : Section prior} {proof : NativeJudgement true scope member}
      (child : Term host scope decls (pack proof)) :
      Term host scope decls (pack (.convert form comparison.identityIso proof))
  | system {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {type : Small c} {form : Derivation c type} {guards : Fin width → WrittenFace scope}
      (table : NativeSystemProofTables.Table scope form guards)
      (rows : ∀ i, Term host (.face scope (face guards i)) (decls.faceExtension _)
        (NativeSystemProofTables.branchProof table i)) :
      Term host scope decls (NativeSystemProofTables.compiled table)

/-- Read the actual recursive source derivation into a cut-free
native certificate, at the exact inferred type and member. -/
def Term.lower {proof : NativeCutProof scope} (_ : Term host scope decls proof) : SurfaceReading scope :=
  proof.normalReading

theorem Term.lower_reads {proof : NativeCutProof scope} (written : Term host scope decls proof) :
    written.lower.inferredMember = proof.inferredMember := by
  change proof.proof.normalizeCuts.quoteDecorated.inferredMember = proof.inferredMember
  exact proof.proof.normalizeCuts.quoteDecorated_member.trans
    (congrArg (InferredMember.mk proof.type proof.member) proof.proof.normalizeCuts_formation)

/-- An original written system embeds with its original recursive
branch material and the same native member and formation. -/
def Term.ofWrittenSystem {type : Small c} {form : Derivation c type} {width : Nat}
    {guards : Fin width → WrittenFace scope} (system : CheckedTermSystems.System host scope decls form guards) :
    Term host scope decls (NativeSystemProofTables.compiled (NativeSystemProofTables.ofWritten system)) :=
  .system (NativeSystemProofTables.ofWritten system) (fun i =>
    .written (system.rows i).written (.ofDecorated (system.rows i).checked.term) (system.rows i).derives)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms
