import CubicalLexicalDirectFullReplay
import CubicalLexicalReplay
import CubicalLexicalDirectCutBoundary
import CubicalLexicalUniverseTypedReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open BoundSides (Dimension)
open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)

/-- Written type and code ascriptions can be used as premises of
dependent elimination and of explicit mixed cuts. The cut index keeps
both written telescopes and the interpretation of their substitution. -/
inductive CutSource : {context : Presheaf.{0}} → {count : Nat} →
    (scope : Telescope context count) → VariableDeclarations scope → Type 1
  | ascribe {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope}
      (type : Expr .formation count scope.dimensionCount) (term : LexicalTerm count scope.dimensionCount) :
      CutSource scope decls
  | ascribeCode {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope}
      (code : Expr .code count scope.dimensionCount) (term : LexicalTerm count scope.dimensionCount) :
      CutSource scope decls
  | ascribeBuilt {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope}
      (type : Expr .formation count scope.dimensionCount) (term : CutSource scope decls) : CutSource scope decls
  | ascribeBuiltCode {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope}
      (code : Expr .code count scope.dimensionCount) (term : CutSource scope decls) : CutSource scope decls
  | name (label : Nat) : CutSource scope decls
  | variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (index : Fin count) : CutSource scope decls
  | cut (context : SubstitutionContext) (term : CutSource context.source context.sourceDecls) :
      CutSource context.target context.targetDecls
  | lambda {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} (head : Derivation context domain)
      (body : CutSource (.term scope domain) (decls.termExtension head)) : CutSource scope decls
  | apply (function argument : CutSource scope decls) : CutSource scope decls
  | pair {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation _ family) (left right : CutSource scope decls) :
      CutSource scope decls
  | first (term : CutSource scope decls) : CutSource scope decls
  | second (term : CutSource scope decls) : CutSource scope decls
  | pathAbstract {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (body : CutSource scope.dimension decls.dimensionExtension) :
      CutSource scope decls
  | pathAt {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (family : Expr .formation count (scope.dimensionCount + 1))
      (lower upper : CutSource scope decls) (body : CutSource scope.dimension decls.dimensionExtension) :
      CutSource scope decls
  | pathApply (term : CutSource scope decls) (position : Dimension scope.dimensionCount) : CutSource scope decls
  | glue {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (formed : DependentGlue.Formation context)
      (base : CutSource scope decls) (part : CutSource (.face scope formed.input.face)
        (decls.faceExtension formed.input.face)) : CutSource scope decls
  | unglue (term : CutSource scope decls) : CutSource scope decls
  | compose {context : Presheaf.{0}} {count arity : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (family : Expr .formation count (scope.dimensionCount + 1))
      (cap : CutSource scope decls) (guards : Fin arity → WrittenFace scope)
      (walls : (i : Fin arity) → CutSource (.dimension (.face scope (guards i).interpret.face))
        (decls.faceExtension (guards i).interpret.face).dimensionExtension) : CutSource scope decls

namespace CutSource

def checkAscription (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    (decls : VariableDeclarations scope) (type : Expr .formation count scope.dimensionCount)
    (term : LexicalTerm count scope.dimensionCount) : Option (SurfaceReading scope) := do
  let formed ← infer host scope decls type
  let item ← Lexical.checkWithDeclarations host.lexical scope decls term formed
  return .ofDecorated item.term

/-- Read every actual use of a mixed substitution into the cut-free
certificate grammar. Applied subterms and dependent projections use
the actual native heads exposed by their already read operands. -/
def eliminate (host : Host) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
      {decls : VariableDeclarations scope} → CutSource scope decls → Option (SurfaceReading scope)
  | _, _, _, decls, .ascribe type term => checkAscription host decls type term
  | _, _, scope, decls, .ascribeCode code term => checkDecoded host scope decls code term
  | _, _, scope, decls, .ascribeBuilt type term => do
    let formed ← infer host scope decls type
    let child ← eliminate host term
    let checked ← child.coerce host.lexical.conversions formed.expected.form
    return .ofDecorated checked.term
  | _, _, scope, decls, .ascribeBuiltCode code term => do
    let formed ← infer host scope decls code
    let child ← eliminate host term
    let checked ← child.coerce host.lexical.conversions formed.formed.expected.form
    return .ofDecorated (formed.atDecodedFormation checked).term
  | _, _, scope, _, .name label => host.lexical.termName scope label
  | _, _, _, decls, .variable index => some (decls.readVariable index)
  | _, _, _, _, .cut ctx term =>
    (eliminate host term).map (fun reading => reading.pull ctx.target ctx.geometry.map)
  | _, _, _, _, .lambda head body =>
    (eliminate host body).map (fun reading => .ofDecorated (.lambda head reading.term))
  | _, _, _, _, .apply fn arg => do
    let function ← eliminate host fn
    let head ← function.productHead
    let argument ← eliminate host arg
    let operand ← argument.coerce host.lexical.conversions head.head
    return head.applyExact operand.term
  | _, _, _, _, .pair head tail lhs rhs => do
    let first ← eliminate host lhs
    let left ← first.coerce host.lexical.conversions head
    let next ← eliminate host rhs
    let right ← next.coerce host.lexical.conversions (.pull tail left.member.member)
    return .ofDecorated (.pair tail left.term right.term)
  | _, _, _, _, .first term => (eliminate host term).bind SurfaceReading.first
  | _, _, _, _, .second term => (eliminate host term).bind SurfaceReading.second
  | _, _, _, _, .pathAbstract body =>
    (eliminate host body).map (fun reading => .ofDecorated (.pathAbstract reading.term))
  | _, _, scope, decls, .pathAt family lower upper body => do
    let formed ← infer host scope.dimension decls.dimensionExtension family
    let low ← eliminate host lower
    let high ← eliminate host upper
    let line ← eliminate host body
    CutBoundary.path host.lexical formed.expected.form low high line
  | _, _, _, _, .pathApply term position =>
    (eliminate host term).bind (fun reading => reading.pathApplyScoped position)
  | _, _, _, _, .glue formed base part => do
    let whole ← eliminate host base
    let localPart ← eliminate host part
    CutBoundary.glue host.lexical formed whole localPart
  | _, _, _, _, .unglue term => (eliminate host term).bind SurfaceReading.unglue
  | _, _, scope, decls, .compose family cap guards walls => do
    let ambient ← infer host scope.dimension decls.dimensionExtension family
    let lower ← eliminate host cap
    let sides ← allTable (fun i => eliminate host (walls i))
    CutBoundary.compose host.lexical ambient lower ⟨_, guards, sides⟩

/-- The rules distinguish checked formation from checking the body.
For elimination, their premises record the actual selected heads. -/
inductive Derives (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
      CutSource scope decls → SurfaceReading scope → Prop
  | ascribe {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {type : Expr .formation count scope.dimensionCount}
      {term : LexicalTerm count scope.dimensionCount} {formed : Lexical.TypeReading context}
      {body : SurfaceAt scope formed.expected.form}
      (formation : Forms host scope decls type formed)
      (checked : Lexical.Checks host.lexical scope decls term formed body) :
      Derives host (decls := decls) (.ascribe type term) (.ofDecorated body.term)
  | ascribeCode {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {code : Expr .code count scope.dimensionCount}
      {term : LexicalTerm count scope.dimensionCount} {formed : Reading context}
      {body : SurfaceAt scope formed.formed.expected.form}
      (formation : Forms host scope decls code formed)
      (checked : Lexical.Checks host.lexical scope decls term formed.formed body) :
      Derives host (decls := decls) (.ascribeCode code term) (.ofDecorated (formed.atDecodedFormation body).term)
  | ascribeBuilt {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {type : Expr .formation count scope.dimensionCount}
      {term : CutSource scope decls} {formed : Lexical.TypeReading context} {reading : SurfaceReading scope}
      {body : SurfaceAt scope formed.expected.form}
      (formation : Forms host scope decls type formed) (accepted : Derives host term reading)
      (checked : reading.coerce host.lexical.conversions formed.expected.form = some body) :
      Derives host (.ascribeBuilt type term) (.ofDecorated body.term)
  | ascribeBuiltCode {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {code : Expr .code count scope.dimensionCount}
      {term : CutSource scope decls} {formed : Reading context} {reading : SurfaceReading scope}
      {body : SurfaceAt scope formed.formed.expected.form}
      (formation : Forms host scope decls code formed) (accepted : Derives host term reading)
      (checked : reading.coerce host.lexical.conversions formed.formed.expected.form = some body) :
      Derives host (.ascribeBuiltCode code term) (.ofDecorated (formed.atDecodedFormation body).term)
  | name {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {label : Nat} {reading : SurfaceReading scope}
      (selected : host.lexical.termName scope label = some reading) :
      Derives host (decls := decls) (.name label) reading
  | variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      (decls : VariableDeclarations scope) (index : Fin count) :
      Derives host (decls := decls) (.variable index) (decls.readVariable index)
  | cut {ctx : SubstitutionContext} {term : CutSource ctx.source ctx.sourceDecls} {reading : SurfaceReading ctx.source}
      (accepted : Derives host term reading) : Derives host (.cut ctx term) (reading.pull ctx.target ctx.geometry.map)
  | lambda {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {head : Derivation context domain}
      {body : CutSource (.term scope domain) (decls.termExtension head)}
      {reading : SurfaceReading (.term scope domain)} (accepted : Derives host body reading) :
      Derives host (decls := decls) (.lambda head body) (.ofDecorated (.lambda head reading.term))
  | apply {decls : VariableDeclarations scope} {fn arg : CutSource scope decls}
      {function argument : SurfaceReading scope} {head : SurfaceReading.ProductHead scope}
      {operand : SurfaceAt scope head.head}
      (fnRead : Derives host fn function) (selected : function.productHead = some head)
      (argRead : Derives host arg argument)
      (checked : argument.coerce host.lexical.conversions head.head = some operand) :
      Derives host (decls := decls) (.apply fn arg) (head.applyExact operand.term)
  | pair {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}
      {head : Derivation context domain} {tail : Derivation _ family} {lhs rhs : CutSource scope decls}
      {first next : SurfaceReading scope} {left : SurfaceAt scope head}
      {right : SurfaceAt scope (.pull tail left.member.member)}
      (firstAt : Derives host lhs first) (leftSelected : first.coerce host.lexical.conversions head = some left)
      (nextAt : Derives host rhs next)
      (rightSelected : next.coerce host.lexical.conversions (.pull tail left.member.member) = some right) :
      Derives host (.pair head tail lhs rhs) (.ofDecorated (.pair tail left.term right.term))
  | first {decls : VariableDeclarations scope} {term : CutSource scope decls} {reading result : SurfaceReading scope}
      (accepted : Derives host term reading) (selected : reading.first = some result) :
      Derives host (decls := decls) (.first term) result
  | second {decls : VariableDeclarations scope} {term : CutSource scope decls} {reading result : SurfaceReading scope}
      (accepted : Derives host term reading) (selected : reading.second = some result) :
      Derives host (decls := decls) (.second term) result
  | pathAbstract {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {body : CutSource scope.dimension decls.dimensionExtension}
      {reading : SurfaceReading scope.dimension} (accepted : Derives host body reading) :
      Derives host (decls := decls) (.pathAbstract body) (.ofDecorated (.pathAbstract reading.term))
  | pathAt {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {family : Expr .formation count (scope.dimensionCount + 1)}
      {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
      {formed : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
      {low high : SurfaceReading scope} {line : SurfaceReading scope.dimension}
      (familyAt : Forms host scope.dimension decls.dimensionExtension family formed)
      (lowAt : Derives host lower low) (highAt : Derives host upper high) (bodyAt : Derives host body line)
      (boundary : CutBoundary.PathPremises host.lexical formed.expected.form low high line) :
      Derives host (.pathAt family lower upper body) boundary.result
  | pathApply {decls : VariableDeclarations scope} {term : CutSource scope decls} {reading result : SurfaceReading scope}
      {position : Dimension scope.dimensionCount}
      (accepted : Derives host term reading) (selected : reading.pathApplyScoped position = some result) :
      Derives host (decls := decls) (.pathApply term position) result
  | glue {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {formed : DependentGlue.Formation context}
      {base : CutSource scope decls}
      {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
      {whole : SurfaceReading scope} {localPart : SurfaceReading (.face scope formed.input.face)}
      (baseAt : Derives host base whole) (partAt : Derives host part localPart)
      (boundary : CutBoundary.GluePremises host.lexical formed whole localPart) :
      Derives host (.glue formed base part) boundary.result
  | unglue {decls : VariableDeclarations scope} {term : CutSource scope decls} {reading result : SurfaceReading scope}
      (accepted : Derives host term reading) (selected : reading.unglue = some result) :
      Derives host (decls := decls) (.unglue term) result
  | compose {context : Presheaf.{0}} {count arity : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {family : Expr .formation count (scope.dimensionCount + 1)}
      {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
      {walls : (i : Fin arity) → CutSource (.dimension (.face scope (guards i).interpret.face))
        (decls.faceExtension (guards i).interpret.face).dimensionExtension}
      {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)} {lower : SurfaceReading scope}
      {sides : (i : Fin arity) → SurfaceReading (.dimension (.face scope (guards i).interpret.face))}
      (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
      (capAt : Derives host cap lower) (wallsAt : ∀ i, Derives host (walls i) (sides i))
      (boundary : CutBoundary.KanPremises host.lexical ambient lower ⟨arity, guards, sides⟩) :
      Derives host (.compose family cap guards walls) boundary.result

theorem Derives.accepts {host : Host} {decls : VariableDeclarations scope}
    {term : CutSource scope decls} {result : SurfaceReading scope} (checked : Derives host term result) :
    eliminate host term = some result := by
  induction checked with
  | ascribe formed body =>
    rw [eliminate, checkAscription, formed.accepts]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [(Lexical.check_iff _ _ _ _ _ _).mpr body]
    rfl
  | ascribeCode formed body =>
    exact (checkDecoded_iff _ _ _ _ _ _).mpr ⟨_, formed, _, body, rfl⟩
  | ascribeBuilt formed _ checked body =>
    simp only [eliminate, formed.accepts, body, Option.bind_eq_bind, Option.bind_some, checked]
    rfl
  | ascribeBuiltCode formed _ checked body =>
    simp only [eliminate, formed.accepts, body, Option.bind_eq_bind, Option.bind_some, checked]
    rfl
  | name found => exact found
  | «variable» decls index => rfl
  | cut _ checked => simp only [eliminate, checked, Option.map_some]
  | lambda _ valid => simp only [eliminate, valid, Option.map_some]
  | apply _ chosen _ converted fn arg =>
    simp only [eliminate, fn, chosen, arg, converted, Option.bind_eq_bind, Option.bind_some]
    rfl
  | pair _ firstSelected _ nextSelected first next =>
    simp only [eliminate, first, firstSelected, next, nextSelected, Option.bind_eq_bind, Option.bind_some]
    rfl
  | first _ selected checked => simp only [eliminate, checked, Option.bind_some, selected]
  | second _ selected checked => simp only [eliminate, checked, Option.bind_some, selected]
  | pathAbstract _ valid => simp only [eliminate, valid, Option.map_some]
  | pathAt formed _ _ _ boundary low high line =>
    simp only [eliminate, formed.accepts, low, high, line, Option.bind_eq_bind, Option.bind_some]
    exact (CutBoundary.path_exact _ _ _ _ _ _).mpr ⟨boundary, rfl⟩
  | pathApply _ selected checked => simp only [eliminate, checked, Option.bind_some, selected]
  | glue _ _ boundary base part =>
    simp only [eliminate, base, part, Option.bind_eq_bind, Option.bind_some]
    exact (CutBoundary.glue_exact _ _ _ _ _).mpr ⟨boundary, rfl⟩
  | unglue _ selected checked => simp only [eliminate, checked, Option.bind_some, selected]
  | compose familyAt _ _ bounded capAt wallsAt =>
    have collected := allTable_complete _ _ wallsAt
    simp only [eliminate, familyAt.accepts, capAt, collected, Option.bind_eq_bind, Option.bind_some]
    exact (CutBoundary.compose_exact _ _ _ _ _).mpr ⟨bounded, rfl⟩

theorem eliminate_reflects (host : Host) {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope}
    (written : CutSource scope decls) (result : SurfaceReading scope) :
    eliminate host written = some result → Derives host written result := by
  induction written with
  | ascribe type term =>
    intro checked
    simp only [eliminate, checkAscription, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at checked
    obtain ⟨goal, formed, body, accepted, rfl⟩ := checked
    exact .ascribe ((infer_iff _ _ _ _ _).mp formed) ((Lexical.check_iff _ _ _ _ _ _).mp accepted)
  | ascribeCode code term =>
    intro checked
    obtain ⟨goal, formed, body, accepted, rfl⟩ := (checkDecoded_iff _ _ _ _ _ _).mp checked
    exact .ascribeCode formed accepted
  | ascribeBuilt type term ih =>
    intro checked
    simp only [eliminate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at checked
    obtain ⟨formed, formedAt, child, childAt, body, bodyAt, rfl⟩ := checked
    exact .ascribeBuilt ((infer_iff _ _ _ _ _).mp formedAt) (ih child childAt) bodyAt
  | ascribeBuiltCode code term ih =>
    intro checked
    simp only [eliminate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at checked
    obtain ⟨formed, formedAt, child, childAt, body, bodyAt, rfl⟩ := checked
    exact .ascribeBuiltCode ((infer_iff _ _ _ _ _).mp formedAt) (ih child childAt) bodyAt
  | name label =>
    intro checked
    exact .name checked
  | «variable» index =>
    intro checked
    rw [eliminate, Option.some.injEq] at checked
    exact checked ▸ (Derives.variable _ index)
  | cut ctx term ih =>
    intro checked
    rw [eliminate] at checked
    obtain ⟨prior, accepted, rfl⟩ := Option.map_eq_some_iff.mp checked
    exact .cut (ih prior accepted)
  | lambda head term ih =>
    intro checked
    rw [eliminate] at checked
    obtain ⟨prior, accepted, rfl⟩ := Option.map_eq_some_iff.mp checked
    exact .lambda (ih prior accepted)
  | apply fn arg fnIH argIH =>
    intro checked
    simp only [eliminate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at checked
    obtain ⟨function, readFn, head, exposed, argument, readArg, converted, accepts, rfl⟩ := checked
    exact .apply (fnIH _ readFn) exposed (argIH _ readArg) accepts
  | pair head tail lhs rhs firstIH nextIH =>
    intro checked
    simp only [eliminate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at checked
    obtain ⟨first, firstAt, left, leftSelected, next, nextAt, right, rightSelected, rfl⟩ := checked
    exact .pair (firstIH _ firstAt) leftSelected (nextIH _ nextAt) rightSelected
  | first term ih =>
    intro checked
    rw [eliminate] at checked
    obtain ⟨prior, accepted, selected⟩ := Option.bind_eq_some_iff.mp checked
    exact .first (ih prior accepted) selected
  | second term ih =>
    intro checked
    rw [eliminate] at checked
    obtain ⟨prior, accepted, selected⟩ := Option.bind_eq_some_iff.mp checked
    exact .second (ih prior accepted) selected
  | pathAbstract body ih =>
    intro checked
    rw [eliminate] at checked
    obtain ⟨prior, accepted, rfl⟩ := Option.map_eq_some_iff.mp checked
    exact .pathAbstract (ih prior accepted)
  | pathAt family lower upper body lowIH highIH bodyIH =>
    intro checked
    simp only [eliminate, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨formed, familyAt, low, lowAt, high, highAt, line, bodyAt, bounded⟩ := checked
    obtain ⟨boundary, rfl⟩ := (CutBoundary.path_exact _ _ _ _ _ _).mp bounded
    exact .pathAt ((infer_iff _ _ _ _ _).mp familyAt) (lowIH _ lowAt) (highIH _ highAt) (bodyIH _ bodyAt) boundary
  | pathApply term position ih =>
    intro checked
    rw [eliminate] at checked
    obtain ⟨prior, accepted, selected⟩ := Option.bind_eq_some_iff.mp checked
    exact .pathApply (ih prior accepted) selected
  | glue formed base part baseIH partIH =>
    intro checked
    simp only [eliminate, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨whole, baseAt, localPart, partAt, bounded⟩ := checked
    obtain ⟨boundary, rfl⟩ := (CutBoundary.glue_exact _ _ _ _ _).mp bounded
    exact .glue (baseIH _ baseAt) (partIH _ partAt) boundary
  | unglue term ih =>
    intro checked
    rw [eliminate] at checked
    obtain ⟨prior, accepted, selected⟩ := Option.bind_eq_some_iff.mp checked
    exact .unglue (ih prior accepted) selected
  | compose family cap guards walls capIH wallsIH =>
    intro checked
    simp only [eliminate, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨ambient, familyAt, lower, lowerAt, sides, sidesAt, bounded⟩ := checked
    obtain ⟨boundary, rfl⟩ := (CutBoundary.compose_exact _ _ _ _ _).mp bounded
    exact .compose ((infer_iff _ _ _ _ _).mp familyAt) (capIH lower lowerAt)
      (fun i => wallsIH i (sides i) (allTable_get sidesAt i)) boundary

theorem eliminate_iff (host : Host) {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope}
    (written : CutSource scope decls) (result : SurfaceReading scope) :
    eliminate host written = some result ↔ Derives host written result :=
  ⟨eliminate_reflects host written result, Derives.accepts⟩

def compile (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (written : CutSource scope decls) : Option (ParameterSurface scope) :=
  (eliminate host written).map (fun reading => .decorated reading.term)

/-- Every checked derivation, including cuts underneath eliminations,
produces written cut-free syntax with its exact native readback. -/
theorem compile_exact {host : Host} {decls : VariableDeclarations scope}
    {written : CutSource scope decls} {reading : SurfaceReading scope} (checked : Derives host written reading) :
    ∃ output, compile host written = some output ∧ output.CutFreeSyntax ∧
      (∀ registry, output.infer registry = some reading.inferredMember) ∧
      output.ruleTree = reading.term.ruleTree := by
  exact ⟨.decorated reading.term, congrArg (Option.map _) checked.accepts, True.intro, fun _ => rfl, rfl⟩

theorem compile_cut_exact {host : Host} {ctx : SubstitutionContext}
    {written : CutSource ctx.source ctx.sourceDecls} {reading : SurfaceReading ctx.source}
    (checked : Derives host written reading) :
    ∃ output, compile host (.cut ctx written) = some output ∧ output.CutFreeSyntax ∧
      (∀ registry, output.infer registry = some
        ⟨reading.type.reindex ctx.geometry.map, reading.member.pull ctx.geometry.map,
          .pull reading.formation ctx.geometry.map⟩) ∧ output.ruleTree = reading.term.ruleTree := by
  obtain ⟨output, computes, cutFree, read, tree⟩ := compile_exact (Derives.cut (ctx := ctx) checked)
  exact ⟨output, computes, cutFree, fun registry =>
    (read registry).trans (congrArg some (reading.pull_reading ctx.target ctx.geometry.map)),
    tree.trans (reading.pull_tree ctx.target ctx.geometry.map)⟩


private theorem coerce_extend {source target : Conversions} (retains : source.Extends target)
    {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    (reading : SurfaceReading scope) (form : Derivation context type) {result : SurfaceAt scope form}
    (accepted : reading.coerce source form = some result) : reading.coerce target form = some result := by
  obtain ⟨iso, found, same⟩ := (reading.coerce_exact source form result).mp accepted
  exact (reading.coerce_exact target form result).mpr
    ⟨iso, retains ⟨context, reading.type, type, reading.formation, form⟩ found, same⟩

/-- Extending the conversion table conserves every earlier successful
rule, including conversions to the dependent second field and to
each individually checked ordered wall. -/
theorem Derives.extendRegistry {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : CutSource scope decls} {reading : SurfaceReading scope}
    (accepted : Derives host written reading) {registry : Conversions}
    (retains : host.lexical.conversions.Extends registry) :
    Derives (host.withConversions registry) written reading := by
  have keeps := Lexical.registry_extension_preserves_judgments host.lexical registry retains
  have moves {site : Presheaf.{0}} {arity : Nat} {localScope : Telescope site arity}
      {type : Small site} (value : SurfaceReading localScope) (form : Derivation site type)
      {result : SurfaceAt localScope form} (found : value.coerce host.lexical.conversions form = some result) :
      value.coerce registry form = some result :=
    coerce_extend retains value form found
  induction accepted with
  | ascribe formed checked => exact .ascribe (formed.extendRegistry retains) (keeps.checking checked)
  | ascribeCode formed checked => exact .ascribeCode (formed.extendRegistry retains) (keeps.checking checked)
  | ascribeBuilt formed _ picked body => exact .ascribeBuilt (formed.extendRegistry retains) body (moves _ _ picked)
  | ascribeBuiltCode formed _ picked body => exact .ascribeBuiltCode (formed.extendRegistry retains) body (moves _ _ picked)
  | name found => exact .name found
  | «variable» decls index => exact .variable decls index
  | cut _ child => exact .cut child
  | lambda _ body => exact .lambda body
  | apply _ selected _ picked fn arg => exact .apply fn selected arg (moves _ _ picked)
  | pair _ left _ right prior next => exact .pair prior (moves _ _ left) next (moves _ _ right)
  | first _ selected child => exact .first child selected
  | second _ selected child => exact .second child selected
  | pathAbstract _ body => exact .pathAbstract body
  | pathAt formed _ _ _ bounded low high line =>
    exact .pathAt (formed.extendRegistry retains) low high line
      ⟨bounded.low, bounded.high, bounded.line, moves _ _ bounded.lowChecked, moves _ _ bounded.highChecked,
        moves _ _ bounded.lineChecked, bounded.boundary, bounded.offered, bounded.fits⟩
  | pathApply _ selected child => exact .pathApply child selected
  | glue _ _ bounded base part =>
    exact .glue base part
      ⟨bounded.whole, bounded.localPart, moves _ _ bounded.baseChecked, moves _ _ bounded.partChecked,
        bounded.boundary, bounded.offered, bounded.fits⟩
  | unglue _ selected child => exact .unglue child selected
  | compose formed _ _ bounded cap walls =>
    exact .compose (formed.extendRegistry retains) cap walls
      ⟨bounded.lower, bounded.walls, moves _ _ bounded.capChecked,
        fun i => moves _ _ (bounded.wallsChecked i), bounded.boundary, bounded.offered, bounded.fits⟩

theorem compile_extendRegistry {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : CutSource scope decls} {output : ParameterSurface scope}
    (accepted : compile host written = some output) {registry : Conversions}
    (retains : host.lexical.conversions.Extends registry) :
    compile (host.withConversions registry) written = some output := by
  obtain ⟨reading, found, rfl⟩ := Option.map_eq_some_iff.mp accepted
  have checked := eliminate_reflects host written reading found
  exact congrArg (Option.map fun reading : SurfaceReading scope => ParameterSurface.decorated reading.term)
    (checked.extendRegistry retains).accepts

end CutSource

section AscriptionReplay

variable {sourceHost targetHost : Host}
variable (typeRules : FullReplayRules sourceHost targetHost)
variable (termRules : Lexical.CubicalReplayRules sourceHost.lexical targetHost.lexical)
variable (ctx : SubstitutionContext)
variable {kind : Kind} {typeCode : Expr kind ctx.n ctx.source.dimensionCount}
variable {bodyCode : ctx.SourceTerm}
variable {formed : kind.Result ctx.old}
variable {body : SurfaceAt ctx.source (kind.formed formed).expected.form}

/-- Connect the actual rechecked direct formation with the old lexical
checking rules at precisely that target formation. -/
theorem recheck_ascription_body
    (allowedType : typeRules.admissible ctx) (allowedTerm : termRules.admissible ctx)
    (formation : Forms sourceHost ctx.source ctx.sourceDecls typeCode formed)
    (checked : Lexical.Checks sourceHost.lexical ctx.source ctx.sourceDecls bodyCode (kind.formed formed) body)
    (compatible : ∀ moved : Rechecked targetHost ctx typeCode formed,
      termRules.aligned ctx (kind.formed formed).expected (kind.formed moved.result).expected moved.compares ∧
        (kind.formed formed).canonicalPath.isSome = (kind.formed moved.result).canonicalPath.isSome) :
    ∃ moved : Rechecked targetHost ctx typeCode formed,
      ∃ result : SurfaceAt ctx.target (kind.formed moved.result).expected.form,
        Lexical.Checks targetHost.lexical ctx.target ctx.targetDecls (bodyCode.subst ctx.written)
          (kind.formed moved.result) result ∧ Section.Compares moved.compares body.member result.member := by
  obtain ⟨moved⟩ := recheckFull typeRules ctx allowedType formation
  obtain ⟨aligned, metadata⟩ := compatible moved
  obtain ⟨result, found, agrees⟩ :=
    Lexical.recheckTerm termRules ctx allowedTerm checked moved.compares aligned metadata
  exact ⟨moved, result, (Lexical.check_iff _ _ _ _ _ _).mp found, agrees⟩

end AscriptionReplay

namespace SurfaceAt

/-- Finish at a literal source pullback after independently rechecking
the target term at its chosen local presentation. -/
def restoreAlong {ctx : SubstitutionContext} {oldType : Small ctx.old} {newType : Small ctx.new}
    (oldForm : Derivation ctx.old oldType) {newForm : Derivation ctx.new newType}
    (result : SurfaceAt ctx.target newForm) (comparison : Comparison newType oldType ctx.geometry.map) :
    SurfaceReading ctx.target :=
  .ofDecorated (.convert (.pull oldForm ctx.geometry.map) comparison.iso result.term)

theorem restoreAlong_exact {ctx : SubstitutionContext} {oldType : Small ctx.old} {newType : Small ctx.new}
    {oldForm : Derivation ctx.old oldType} {newForm : Derivation ctx.new newType}
    (body : SurfaceAt ctx.source oldForm) (result : SurfaceAt ctx.target newForm)
    (comparison : Comparison newType oldType ctx.geometry.map)
    (agrees : Section.Compares comparison body.member result.member) :
    (restoreAlong oldForm result comparison).inferredMember =
      ⟨oldType.reindex ctx.geometry.map, body.member.pull ctx.geometry.map, .pull oldForm ctx.geometry.map⟩ := by
  change (⟨oldType.reindex ctx.geometry.map, convert comparison.iso result.member, .pull oldForm ctx.geometry.map⟩ :
    InferredMember ctx.new) = _
  rw [CutFreeJudgement.convert_to_pull comparison agrees]

end SurfaceAt

private theorem section_compares_cast_types {old new : Presheaf.{0}} {change : Map new old}
    {first final : Small old} {next last : Small new}
    (oldEq : first = final) (newEq : next = last) (comparison : Comparison next first change)
    {left : Section first} {right : Section next} (agrees : Section.Compares comparison left right) :
    Section.Compares
      (cast (congrArg (fun type => Comparison type final change) newEq)
        (cast (congrArg (fun type => Comparison next type change) oldEq) comparison))
      (cast (congrArg Section oldEq) left) (cast (congrArg Section newEq) right) := by
  subst final
  subst last
  exact agrees

theorem compareDecodedSections {ctx : SubstitutionContext} (first : Reading ctx.old) (next : Reading ctx.new)
    (comparison : Comparison next.formed.expected.type first.formed.expected.type ctx.geometry.map)
    (body : SurfaceAt ctx.source first.formed.expected.form)
    (result : SurfaceAt ctx.target next.formed.expected.form)
    (agrees : Section.Compares comparison body.member result.member) :
    Section.Compares (compareDecoding ctx.geometry.map first next comparison)
      (first.atDecodedFormation body).member (next.atDecodedFormation result).member := by
  rw [first.atDecodedFormation_member body, next.atDecodedFormation_member result]
  exact section_compares_cast_types first.decodes.symm next.decodes.symm comparison agrees

/-- The cut-free compiler and independent rechecking of the substituted
type ascription give the same exact reading once the latter is restored
to the declared pullback formation. -/
theorem compile_rechecked_cut {sourceHost targetHost : Host}
    (typeRules : FullReplayRules sourceHost targetHost)
    (termRules : Lexical.CubicalReplayRules sourceHost.lexical targetHost.lexical) (ctx : SubstitutionContext)
    (allowedType : typeRules.admissible ctx) (allowedTerm : termRules.admissible ctx)
    {typeCode : Expr .formation ctx.n ctx.source.dimensionCount} {bodyCode : ctx.SourceTerm}
    {formed : Lexical.TypeReading ctx.old} {body : SurfaceAt ctx.source formed.expected.form}
    (formation : Forms sourceHost ctx.source ctx.sourceDecls typeCode formed)
    (checked : Lexical.Checks sourceHost.lexical ctx.source ctx.sourceDecls bodyCode formed body)
    (compatible : ∀ moved : Rechecked targetHost ctx typeCode formed,
      termRules.aligned ctx formed.expected moved.result.expected moved.compares ∧
      formed.canonicalPath.isSome = moved.result.canonicalPath.isSome) :
    ∃ moved : Rechecked targetHost ctx typeCode formed,
      ∃ result : SurfaceAt ctx.target moved.result.expected.form,
        (CutSource.eliminate targetHost (.ascribe (decls := ctx.targetDecls)
          (typeCode.subst ctx.written) (bodyCode.subst ctx.written))) = some (.ofDecorated result.term) ∧
        ∀ receiver, (CutSource.compile sourceHost (.cut ctx (.ascribe typeCode bodyCode))).bind
          (ParameterSurface.infer receiver) =
          some (SurfaceAt.restoreAlong formed.expected.form result moved.compares).inferredMember := by
  obtain ⟨moved, result, next, agrees⟩ :=
    recheck_ascription_body typeRules termRules ctx allowedType allowedTerm formation checked compatible
  refine ⟨moved, result, (CutSource.Derives.ascribe moved.forms next).accepts, ?_⟩
  obtain ⟨output, compiled, _, reads, _⟩ :=
    CutSource.compile_cut_exact (ctx := ctx) (CutSource.Derives.ascribe formation checked)
  intro receiver
  rw [compiled, Option.bind_some, reads receiver, SurfaceAt.restoreAlong_exact body result moved.compares agrees]
  exact congrArg (fun f => some (InferredMember.mk _ (body.member.pull ctx.geometry.map) (.pull f ctx.geometry.map)))
    body.formation

/-- Decoded ascriptions first recheck at their constructor presentation.
The comparison then moves to the literal decoded families and restores
the result to the same formation as the compiled explicit cut. -/
theorem compile_rechecked_decoded_cut {sourceHost targetHost : Host}
    (typeRules : FullReplayRules sourceHost targetHost)
    (termRules : Lexical.CubicalReplayRules sourceHost.lexical targetHost.lexical) (ctx : SubstitutionContext)
    (allowedType : typeRules.admissible ctx) (allowedTerm : termRules.admissible ctx)
    {typeCode : Expr .code ctx.n ctx.source.dimensionCount} {bodyCode : ctx.SourceTerm}
    {formed : Reading ctx.old} {body : SurfaceAt ctx.source formed.formed.expected.form}
    (formation : Forms sourceHost ctx.source ctx.sourceDecls typeCode formed)
    (checked : Lexical.Checks sourceHost.lexical ctx.source ctx.sourceDecls bodyCode formed.formed body)
    (compatible : ∀ moved : Rechecked targetHost ctx typeCode formed,
      termRules.aligned ctx formed.formed.expected moved.result.formed.expected moved.compares ∧
      formed.formed.canonicalPath.isSome = moved.result.formed.canonicalPath.isSome) :
    ∃ moved : Rechecked targetHost ctx typeCode formed,
      ∃ result : SurfaceAt ctx.target moved.result.formed.expected.form,
        (CutSource.eliminate targetHost (.ascribeCode (decls := ctx.targetDecls)
          (typeCode.subst ctx.written) (bodyCode.subst ctx.written))) =
          some (.ofDecorated (moved.result.atDecodedFormation result).term) ∧
        ∀ receiver, (CutSource.compile sourceHost (.cut ctx (.ascribeCode typeCode bodyCode))).bind
          (ParameterSurface.infer receiver) =
          some (SurfaceAt.restoreAlong formed.asType.form (moved.result.atDecodedFormation result)
            moved.decode.compares).inferredMember := by
  obtain ⟨moved, result, next, agrees⟩ :=
    recheck_ascription_body typeRules termRules ctx allowedType allowedTerm formation checked compatible
  refine ⟨moved, result, (CutSource.Derives.ascribeCode moved.forms next).accepts, ?_⟩
  have transported : Section.Compares moved.decode.compares (formed.atDecodedFormation body).member
      (moved.result.atDecodedFormation result).member :=
    compareDecodedSections formed moved.result moved.compares body result agrees
  obtain ⟨output, compiled, _, reads, _⟩ :=
    CutSource.compile_cut_exact (ctx := ctx) (CutSource.Derives.ascribeCode formation checked)
  intro receiver
  rw [compiled, Option.bind_some, reads receiver,
    SurfaceAt.restoreAlong_exact (formed.atDecodedFormation body)
      (moved.result.atDecodedFormation result) moved.decode.compares transported]
  rfl


namespace CutProjectionExample

open PresheafNat (terminal fibrantNat)
open NativeJudgement (RuleTree)
open PathConfluenceObstruction (registry eqIso)

private def natAt (context : Presheaf.{0}) : Small context :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def number (context : Presheaf.{0}) (n : Nat) : Section (natAt context) :=
  let atTerminal : Section fibrantNat :=
    ⟨⟨fun point => ⟨point, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  atTerminal.pull ⟨fun _ => (), fun _ _ => rfl⟩

private def pairType (context : Presheaf.{0}) : ExpectedType context :=
  ⟨_, .sigma (.given (natAt context)) (.given (natAt (natAt context).family.total))⟩

private def pairAt (scope : Telescope context count) : SurfaceReading scope :=
  let low := number context 7
  let high := (number (natAt context).family.total 11).pull low.member
  .ofDecorated (.given (pairType context).form (pairTerm low high))

private noncomputable def host : Host where
  lexical := {
    conversions := registry
    typeName {context} {_} _ _ := some ⟨natAt context, .given (natAt context)⟩
    termName scope _ := some (pairAt scope)
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private abbrev root := Telescope.empty terminal
private def decls := VariableDeclarations.default root
private def ctx : SubstitutionContext :=
  ⟨root.dimension, root, .singleDimension .bottom, LexicalSubstitution.Geometry.singleDimension root .bottom,
    decls.dimensionExtension, decls⟩

private def checkedPair (scope : Telescope context count) : SurfaceAt scope (pairType context).form :=
  ⟨_, .convert (pairType context).form (eqIso rfl) (pairAt scope).term, rfl⟩

private def written : CutSource ctx.source ctx.sourceDecls :=
  .ascribe (.sigma (.name 0) (.name 0)) (.name 0)

private theorem sourceChecks : CutSource.Derives host written (.ofDecorated (checkedPair ctx.source).term) := by
  refine CutSource.Derives.ascribe (formed := ⟨pairType ctx.old, none⟩) (body := checkedPair ctx.source) ?_ ?_
  · let head : Lexical.TypeReading ctx.old := ⟨⟨natAt ctx.old, .given (natAt ctx.old)⟩, none⟩
    let tail : Lexical.TypeReading head.expected.type.family.total :=
      ⟨⟨natAt _, .given (natAt _)⟩, none⟩
    have first : Forms host ctx.source ctx.sourceDecls (.name (kind := .formation) 0) head := .typeName rfl
    have next : Forms host (.term ctx.source head.expected.type)
        (ctx.sourceDecls.termExtension head.expected.form) (.name (kind := .formation) 0) tail := .typeName rfl
    exact .sigma first next
  · have known : Lexical.Synthesizes host.lexical ctx.source ctx.sourceDecls (.name 0) (pairAt ctx.source) :=
      .name rfl
    have selected : registry.query (pairAt ctx.source).formation (pairType ctx.old).form = some (eqIso rfl) := by
      classical
      change (if equality : (pairType ctx.old).type = (pairType ctx.old).type
        then some (eqIso equality) else none) = _
      rw [dite_eq_left rfl]
      rfl
    exact .convert known selected

/-- Specialize the interval of a checked pair under a dependent
elimination. The pulled formation still exposes the native sum head
and the compiled output carries only the projection and the given leaf. -/
theorem cut_below_first_projection :
    ∃ output, CutSource.compile host (.first (.cut ctx written)) = some output ∧
      output.CutFreeSyntax ∧ output.ruleTree = .node .first [.node .leaf []] := by
  let before := SurfaceReading.ofDecorated (checkedPair ctx.source).term
  let pulled := before.pull ctx.target ctx.geometry.map
  have shape : ∃ first next, pulled.formation.ordinaryEtaShape = .pair first next := by
    rw [show pulled.formation = .pull (pairType ctx.old).form ctx.geometry.map from
      before.term.pull_formation ctx.target ctx.geometry.map]
    exact ⟨_, _, rfl⟩
  obtain ⟨sum, exposed⟩ := Option.isSome_iff_exists.mp ((pulled.sumHead_available).mpr shape)
  have selected : pulled.first = some sum.firstExact :=
    (SurfaceReading.first_exact _ _).mpr ⟨sum, exposed, rfl⟩
  obtain ⟨output, compiled, cutFree, _, tree⟩ :=
    CutSource.compile_exact (CutSource.Derives.first (CutSource.Derives.cut (ctx := ctx) sourceChecks) selected)
  refine ⟨output, compiled, cutFree, ?_⟩
  rw [tree]
  change RuleTree.node .first [sum.term.ruleTree] = _
  rw [SurfaceReading.sumHead_tree pulled exposed, before.pull_tree ctx.target ctx.geometry.map]
  rfl


private def domainForm : Derivation terminal (natAt terminal) := .given (natAt terminal)
private abbrev lambdaScope := Telescope.term root (natAt terminal)
private def lambdaDecls := decls.termExtension domainForm

private def inside : SubstitutionContext :=
  ⟨lambdaScope.dimension, lambdaScope, .singleDimension .top, LexicalSubstitution.Geometry.singleDimension lambdaScope .top,
    lambdaDecls.dimensionExtension, lambdaDecls⟩

private def termAt (scope : Telescope context count) (label : Nat) : SurfaceReading scope :=
  .ofDecorated (.given (.given (natAt context)) (number context label))

private noncomputable def lambdaHost : Host :=
  { host with lexical := { host.lexical with termName := fun scope label => some (termAt scope label) } }

private def fnCode : CutSource root decls :=
  .lambda domainForm (.cut inside (.variable (0 : Fin 1)))

private def lastVar : SurfaceReading inside.source := inside.sourceDecls.readVariable (0 : Fin 1)
private def replayedBody := lastVar.pull inside.target inside.geometry.map
private def abstraction : SurfaceReading root :=
  .ofDecorated (.lambda domainForm replayedBody.term)
private def actualProduct : SurfaceReading.ProductHead root :=
  ⟨_, _, domainForm, replayedBody.formation, abstraction.member, abstraction.term, rfl⟩

private def actualArgument : SurfaceAt root domainForm :=
  ⟨_, .convert domainForm (eqIso rfl) (termAt root 7).term, rfl⟩

private def application := actualProduct.applyExact actualArgument.term

private theorem applicationChecks :
    CutSource.Derives lambdaHost (.apply fnCode (.name 7)) application := by
  have fn : CutSource.Derives lambdaHost fnCode abstraction :=
    .lambda (.cut (.variable inside.sourceDecls (0 : Fin 1)))
  have arg : CutSource.Derives lambdaHost (.name (decls := decls) 7) (termAt root 7) := .name rfl
  have query : registry.query (termAt root 7).formation domainForm = some (eqIso rfl) := by
    classical
    change (if equality : natAt terminal = natAt terminal
      then some (eqIso equality) else none) = _
    rw [dite_eq_left rfl]
    rfl
  exact .apply fn rfl arg ((SurfaceReading.coerce_exact _ _ _ _).mpr ⟨_, query, rfl⟩)

/-- A cut inside a lambda body is removed before applying the lambda.
The actual first-order application evaluates at the supplied numeral. -/
theorem cut_under_lambda_applies :
    ∃ output, CutSource.compile lambdaHost (.apply fnCode (.name 7)) = some output ∧
      output.CutFreeSyntax ∧ output.ruleTree = .node .apply [.node .lambda [.node .leaf []], .node .leaf []] ∧
      (application.member.member.apply (d := 0) ()).2 = (7 : Nat) := by
  obtain ⟨output, compiled, cutFree, _, tree⟩ := CutSource.compile_exact applicationChecks
  refine ⟨output, compiled, cutFree, ?_, ?_⟩
  · rw [tree]
    change RuleTree.node .apply [.node .lambda [replayedBody.term.ruleTree], .node .leaf []] = _
    rw [replayedBody, lastVar.pull_tree inside.target inside.geometry.map]
    rfl
  · rfl

end CutProjectionExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct
