import CubicalParameterSurfaceSyntax

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ParameterRaw (RawScope Operator)
open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

namespace SurfaceReading

variable {context : Presheaf.{0}} {scope : Telescope context count}

def pair (registry : Conversions) {domain : Small context} {bodyType : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (left right : SurfaceReading scope) : Option (SurfaceReading scope) := do
  let first ← left.coerce registry head
  let second ← right.coerce registry (.pull tail first.member.member)
  return ofDecorated (.pair tail first.term second.term)

def annotatedApply (registry : Conversions) {domain : Small context} {bodyType : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (fn arg : SurfaceReading scope) : Option (SurfaceReading scope) := do
  let function ← fn.coerce registry (.pi head tail)
  let argument ← arg.coerce registry head
  return ofDecorated (.apply tail function.term argument.term)

def annotatedFirst (registry : Conversions) {domain : Small context} {bodyType : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (operand : SurfaceReading scope) : Option (SurfaceReading scope) := do
  let operand ← operand.coerce registry (.sigma head tail)
  return ofDecorated (.first head operand.term)

def annotatedSecond (registry : Conversions) {domain : Small context} {bodyType : Small domain.family.total}
    (head : Derivation context domain) (tail : Derivation domain.family.total bodyType)
    (operand : SurfaceReading scope) : Option (SurfaceReading scope) := do
  let operand ← operand.coerce registry (.sigma head tail)
  return ofDecorated (.second tail operand.term)

private def endpointTerms (written : WrittenPathAbstraction context)
    (lower : SurfaceAt scope (written.endpointFormation false))
    (upper : SurfaceAt scope (written.endpointFormation true)) :
    (side : Bool) → ParameterDecorated scope (written.endpoints lower.member upper.member side)
  | false => lower.term
  | true => upper.term

def declaredPath (registry : Conversions) (written : WrittenPathAbstraction context)
    (lower upper : SurfaceReading scope) (body : SurfaceReading (.dimension scope)) :
    Option (SurfaceReading scope) := do
  let lower ← lower.coerce registry (written.endpointFormation false)
  let upper ← upper.coerce registry (written.endpointFormation true)
  let middle ← body.coerce registry written.formation
  let ends := written.endpoints lower.member upper.member
  if ready : written.boundary.test middle.member ends = true then
    some (ofDecorated (.pathAbstractAt (endpointTerms written lower upper) middle.term
      ((written.boundary.exact _ _).mp ready)))
  else none

def glue (registry : Conversions) (formed : DependentGlue.Formation context)
    (agreement : DependentGlue.BoundaryCheck formed.input) (base : SurfaceReading scope)
    (part : SurfaceReading (.face scope formed.input.face)) : Option (SurfaceReading scope) := do
  let total ← base.coerce registry formed.base
  let onFace ← part.coerce registry formed.part
  if ready : agreement.test total.member onFace.member = true then
    some (ofDecorated (.glue formed total.term onFace.term ((agreement.exact _ _).mp ready)))
  else none

def compose (registry : Conversions) {arity : Nat} (written : CodedComposition scope arity)
    (cap : SurfaceReading scope) (walls : (i : Fin arity) → SurfaceReading (written.sideScope i)) :
    Option (SurfaceReading scope) := do
  let lower ← cap.coerce registry written.capFormation
  let sides ← allTable (fun i => (walls i).coerce registry (written.sideFormation i))
  if ready : written.boundary.test lower.member (fun i => (sides i).member) = true then
    some (ofDecorated (.compose written.faces written.guards rfl written.formed lower.term
      (fun i => (sides i).term) ((written.boundary.exact _ _).mp ready)))
  else none

def ascribeRussell (registry : Conversions) {carrier : Small context} (formed : Derivation context carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) (code value : SurfaceReading scope) :
    Option (SurfaceReading scope) := do
  let actual ← code.coerce registry formed
  let checked ← value.coerce registry (DependentRussell.selectedFormation actual.member meaning)
  return ofDecorated (.ascribeRussell meaning actual.term checked.term)

end SurfaceReading

namespace SurfaceHead

/-- Replay the original checking annotations on already synthesized
operands. Unlike re-inference of an erased reading, this keeps each
operand term and the exact local certificates selected by the checker. -/
def checkAnnotated (registry : Conversions)
    (path : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count},
      SurfaceReading scope → WrittenPosition scope → Option (SurfaceReading scope))
    (unglue : ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count},
      SurfaceReading scope → Option (SurfaceReading scope)) :
    {scope : RawScope} → (head : Operator scope) →
      ((i : Fin head.arity) → SurfaceReading (head.operandScope i).telescope) →
      Option (SurfaceReading scope.telescope)
  | _, .given form member, _ => some (SurfaceReading.ofDecorated (.given form member))
  | _, .variable scope index, _ => some (SurfaceReading.ofDecorated (.variable scope index))
  | _, .lambda form, children => some (SurfaceReading.ofDecorated (.lambda form (children 0).term))
  | _, .apply head tail, children =>
    SurfaceReading.annotatedApply registry head tail (children 0) (children 1)
  | _, .pair head tail, children => SurfaceReading.pair registry head tail (children 0) (children 1)
  | _, .first head tail, children => SurfaceReading.annotatedFirst registry head tail (children 0)
  | _, .second head tail, children => SurfaceReading.annotatedSecond registry head tail (children 0)
  | _, .substitute (change := change) scope _, children => some ((children 0).pull scope change)
  | _, .ascribe form, children =>
    ((children 0).coerce registry form).map fun checked => SurfaceReading.ofDecorated checked.term
  | _, .pathAbstract _, children => some (SurfaceReading.ofDecorated (.pathAbstract (children 0).term))
  | _, .pathAbstractAt _ written, children =>
    SurfaceReading.declaredPath registry written (children 0) (children 1) (children 2)
  | _, .pathApply position, children => path (children 0) position
  | _, .glue formed test, children => SurfaceReading.glue registry formed test (children 0) (children 1)
  | _, .unglue _, children => unglue (children 0)
  | _, .ascribeRussell formed meaning, children =>
    SurfaceReading.ascribeRussell registry formed meaning (children 0) (children 1)
  | _, .compose written, children =>
    SurfaceReading.compose registry written (children 0) (fun i => children i.succ)

end SurfaceHead

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma
