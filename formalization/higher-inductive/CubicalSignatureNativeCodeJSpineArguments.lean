import CubicalSignatureNativeCodeJArgumentSpine

namespace NatCubical.Glue.Sections.SignatureNativeCodeJSpineArguments

open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureNativeInstalledUniverseSpines (Operand apply parse parse_exact)
open SignatureNativeCodeJArgumentSpine (Occurrence occurrences mem_occurrences evaluateSuffix elaborate_apply)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)

universe u

noncomputable section

/-- Read the actual kernel at the precise five written operands. -/
abbrev KernelReads (host : Host.{u}) (scope : Scope.{u}) :=
  (start motive method endpoint proof : RawTerm) → Option (Elimination host scope start motive method endpoint proof)

def isLiteralCodeJ : Operand → Bool
  | .positive (.codeJ _ _ _ _ _) => true
  | _ => false

/-- Each checked result is indexed by its original argument syntax. -/
inductive CheckedArgument (host : Host.{u}) (scope : Scope.{u}) : Operand → Type (u+2) where
  | ordinary (operand : Operand) : CheckedArgument host scope operand
  | codeJ {start motive method endpoint proof : RawTerm}
      (found : Elimination host scope start motive method endpoint proof) :
      CheckedArgument host scope (.positive (.codeJ start motive method endpoint proof))

namespace CheckedArgument

variable {host : Host.{u}} {scope : Scope.{u}}

def read (kernels : KernelReads host scope) : (operand : Operand) → Option (CheckedArgument host scope operand)
  | .positive (.codeJ start motive method endpoint proof) =>
      (kernels start motive method endpoint proof).map .codeJ
  | operand => some (.ordinary operand)

def marked {operand : Operand} : CheckedArgument host scope operand → Bool
  | .ordinary _ => false
  | .codeJ _ => true

theorem read_marks (kernels : KernelReads host scope) {operand : Operand} {checked : CheckedArgument host scope operand}
    (found : read kernels operand = some checked) : checked.marked = isLiteralCodeJ operand := by
  cases operand with
  | external _ => cases found; rfl
  | positive source =>
    cases source with
    | codeJ _ _ _ _ _ =>
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
      rfl
    | _ => cases found; rfl

def evaluate (before : Option (Value scope.total)) {operand : Operand} :
    CheckedArgument host scope operand → Option (Value scope.total)
  | .ordinary operand => evaluateSuffix host scope before [operand]
  | .codeJ found => before.bind fun function => Value.positiveApply host.identity function found.output

theorem evaluate_exact (before : Option (Value scope.total)) {operand : Operand}
    (checked : CheckedArgument host scope operand) : checked.evaluate before = evaluateSuffix host scope before [operand] := by
  cases checked with
  | ordinary _ => rfl
  | codeJ found =>
    change before.bind (fun function => Value.positiveApply host.identity function found.output) =
      before.bind (fun function => (RawTerm.elaborate host scope (.codeJ _ _ _ _ _)).bind
        (Value.positiveApply host.identity function))
    rw [found.checks] <;> rfl

end CheckedArgument

/-- The ordered plan contains one entry per original cut. Repeated
    argument syntax occupies a separate constructor at each position. -/
inductive CheckedArguments (host : Host.{u}) (scope : Scope.{u}) : List Operand → Type (u+2) where
  | nil : CheckedArguments host scope []
  | cons {operand : Operand} {rest : List Operand} (first : CheckedArgument host scope operand)
      (later : CheckedArguments host scope rest) : CheckedArguments host scope (operand :: rest)

namespace CheckedArguments

variable {host : Host.{u}} {scope : Scope.{u}}

def read (kernels : KernelReads host scope) : (operands : List Operand) → Option (CheckedArguments host scope operands)
  | [] => some .nil
  | operand :: rest => do
      let first ← CheckedArgument.read kernels operand
      let later ← read kernels rest
      return .cons first later

def markPattern : {operands : List Operand} → CheckedArguments host scope operands → List Bool
  | _, .nil => []
  | _, .cons first later => first.marked :: later.markPattern

/-- Successful parsing checks each literal code J exactly at its written argument position. -/
theorem read_marks (kernels : KernelReads host scope) {operands : List Operand} {checked : CheckedArguments host scope operands}
    (found : read kernels operands = some checked) : checked.markPattern = operands.map isLiteralCodeJ := by
  induction operands with
  | nil => cases found; rfl
  | cons operand rest recurse =>
    obtain ⟨first, atFirst, tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨later, atTail, exactPlan⟩ := Option.bind_eq_some_iff.mp tail
    have checkedAt := Option.some.inj exactPlan
    subst checked
    change first.marked :: later.markPattern = _
    rw [List.map_cons, CheckedArgument.read_marks kernels atFirst, recurse atTail]

def evaluate : {operands : List Operand} → CheckedArguments host scope operands →
    Option (Value scope.total) → Option (Value scope.total)
  | _, .nil, before => before
  | _, .cons first later, before => later.evaluate (first.evaluate before)

theorem evaluate_exact {operands : List Operand} (checked : CheckedArguments host scope operands)
    (before : Option (Value scope.total)) : checked.evaluate before = evaluateSuffix host scope before operands := by
  induction checked generalizing before with
  | nil => rfl
  | cons first later recurse =>
    rw [evaluate, recurse, first.evaluate_exact]
    rfl

end CheckedArguments

/-- The original list splits at this exact zero-based argument position. -/
structure Location (host : Host.{u}) (scope : Scope.{u}) (operands : List Operand) where
  before : List Operand
  start : RawTerm
  motive : RawTerm
  method : RawTerm
  endpoint : RawTerm
  proof : RawTerm
  after : List Operand
  kernel : Elimination host scope start motive method endpoint proof
  split : operands = before ++ .positive (.codeJ start motive method endpoint proof) :: after

namespace Location

variable {host : Host.{u}} {scope : Scope.{u}} {operands : List Operand} (located : Location host scope operands)

abbrev position := located.before.length

abbrev argument := RawTerm.codeJ located.start located.motive located.method located.endpoint located.proof

theorem operand_at : operands[located.position]? = some (.positive located.argument) := by
  calc
    operands[located.position]? = (located.before ++ .positive located.argument :: located.after)[located.position]? :=
      congrArg (fun items : List Operand => items[located.position]?) located.split
    _ = some (.positive located.argument) := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl

def occurrence {source : RawTerm} {slot : Nat} (parsed : parse source = some (slot, operands)) : Occurrence source where
  «prefix» := apply (.variable slot) located.before
  start := located.start
  motive := located.motive
  method := located.method
  endpoint := located.endpoint
  proof := located.proof
  suffix := located.after
  reconstruct := by
    exact (parse_exact parsed).symm.trans ((congrArg (apply (.variable slot)) located.split).trans List.foldl_append)

theorem occurrence_mem {source : RawTerm} {slot : Nat} (parsed : parse source = some (slot, operands)) :
    located.occurrence parsed ∈ occurrences source :=
  mem_occurrences (located.occurrence parsed)

end Location

namespace CheckedArguments

variable {host : Host.{u}} {scope : Scope.{u}}

private def collect (before : List Operand) : {operands : List Operand} → CheckedArguments host scope operands →
    List (Location host scope (before ++ operands))
  | _, .nil => []
  | _, .cons (operand := operand) (rest := rest) selected later => by
    have aligned : (before ++ [operand]) ++ rest = before ++ operand :: rest := List.append_assoc before [operand] rest
    let next := (collect (before ++ [operand]) later).map fun located => aligned ▸ located
    cases selected with
    | ordinary _ => exact next
    | codeJ found => exact ⟨before, _, _, _, _, _, rest, found, rfl⟩ :: next

def locations {operands : List Operand} (checked : CheckedArguments host scope operands) :
    List (Location host scope operands) := collect [] checked

end CheckedArguments

/-- The checked plan stays at the literal address of the installed function. -/
structure Spine (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) where
  address : Nat
  operands : List Operand
  parsed : parse source = some (address, operands)
  plan : CheckedArguments host scope operands

variable (host : Host.{u}) (scope : Scope.{u})

def read (kernels : KernelReads host scope) (source : RawTerm) : Option (Spine host scope source) :=
  (parse source).attach.bind fun parsed =>
    (CheckedArguments.read kernels parsed.val.2).map fun plan => ⟨parsed.val.1, parsed.val.2, parsed.property, plan⟩

def readOriginal (source : RawTerm) : Option (Spine host scope source) :=
  read host scope (readCodeJ host scope) source

namespace Spine

variable {host scope} {source : RawTerm} (spine : Spine host scope source)

theorem reconstruct : source = apply (.variable spine.address) spine.operands :=
  (parse_exact spine.parsed).symm

abbrev locations := spine.plan.locations

def evaluate : Option (Value scope.total) :=
  spine.plan.evaluate (RawTerm.elaborate host scope (.variable spine.address))

theorem elaborates : RawTerm.elaborate host scope source = spine.evaluate := by
  calc
    RawTerm.elaborate host scope source = RawTerm.elaborate host scope (apply (.variable spine.address) spine.operands) :=
      congrArg (RawTerm.elaborate host scope) spine.reconstruct
    _ = evaluateSuffix host scope (RawTerm.elaborate host scope (.variable spine.address)) spine.operands :=
      elaborate_apply host scope (.variable spine.address) spine.operands
    _ = spine.evaluate := (spine.plan.evaluate_exact _).symm

theorem formation : RawType.elaborate host scope (.decode source) =
    (spine.evaluate.bind Host.asCode).map TypeForm.decoded := by
  change ((RawTerm.elaborate host scope source).bind Host.asCode).map TypeForm.decoded = _
  rw [spine.elaborates]

end Spine
end
end NatCubical.Glue.Sections.SignatureNativeCodeJSpineArguments
