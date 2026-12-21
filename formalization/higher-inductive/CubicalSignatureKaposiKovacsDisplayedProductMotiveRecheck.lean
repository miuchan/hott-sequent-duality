import CubicalSignatureKaposiKovacsDisplayedScopedEvaluationAdequacy

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProductMotiveRecheck

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader BodyReader readCode readCode_at_size readInfinitaryProduct infinitaryProduct_iff)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Readback)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (compile)

universe u

/-- Locate the written product motive at the J head of a sequence of
small applications. -/
inductive Site : RawTerm → Nat → RawTerm → Type where
  | memberJ (type point method endpoint proof : RawTerm) {token : Nat} {body : RawTerm} :
      Site (.memberJ type point (.infinitaryProduct token body) method endpoint proof) token body
  | codeJ (type method endpoint proof : RawTerm) {token : Nat} {body : RawTerm} :
      Site (.codeJ type (.infinitaryProduct token body) method endpoint proof) token body
  | application {source : RawTerm} {token : Nat} {body : RawTerm}
      (earlier : Site source token body) (argument : Nat) :
      Site (.infinitaryApply source argument) token body

namespace Site

variable {source body : RawTerm} {token : Nat} (site : Site source token body)

include site in
theorem motive_size : sizeOf (RawTerm.infinitaryProduct token body) + 1 ≤ sizeOf source := by
  induction site with
  | memberJ => simp only [RawTerm.memberJ.sizeOf_spec]; omega
  | codeJ => simp only [RawTerm.codeJ.sizeOf_spec]; omega
  | application _ _ earlier => simp only [RawTerm.infinitaryApply.sizeOf_spec]; omega

include site in
theorem motive_fuel {depth : Nat} (enough : sizeOf source ≤ depth+1) :
    sizeOf (RawTerm.infinitaryProduct token body) ≤ depth := by
  have measured := site.motive_size
  omega

include site in
theorem body_fuel {depth : Nat} (enough : sizeOf source ≤ depth+2) :
    sizeOf body ≤ depth := by
  have measured := site.motive_size
  simp only [RawTerm.infinitaryProduct.sizeOf_spec] at measured
  omega

end Site

noncomputable section

private def readAt (host : Host.{u}) (depth : Nat) : BodyReader host :=
  fun reader raw => readCode depth reader raw

private def readAtSize (host : Host.{u}) : BodyReader host :=
  fun reader raw => readCode (sizeOf raw) reader raw

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  (reader : Reader host over) {source body : RawTerm} {token depth : Nat}
  (site : Site source token body) (enough : sizeOf source ≤ depth+2)

include site enough in
/-- A small-application spine spends no opening depth. The original
motive body is read at exactly the same result as its own size
budget after the two openings. -/
theorem body_recheck
    (external : Fibrant.{u+1,u} scope.base) :
    readCode depth (reader.openExternal external) body =
      readCode (sizeOf body) (reader.openExternal external) body :=
  readCode_at_size (reader.openExternal external) (site.body_fuel enough)

include site enough in
/-- Preserve the whole checked product, including its chosen
displayed body witness, when rechecking at the intrinsic budget. -/
theorem product_rule_recheck :
    readInfinitaryProduct reader (readAt host depth) token body =
      readInfinitaryProduct reader (readAtSize host) token body := by
  unfold readInfinitaryProduct
  split
  · rfl
  · rename_i external read
    exact congrArg (fun chosen => chosen.map (compile over read)) (body_recheck reader site enough external)

include site enough in
/-- At the first opening the product rule uses the remaining depth
for its codomain. When the compound source has no stored code, the
actual reader exposes exactly the result of that rule. -/
theorem read_motive_rechecks
    (noStored : reader.codes (.infinitaryProduct token body) = none) :
    readCode (depth+1) reader (.infinitaryProduct token body) =
      readInfinitaryProduct reader (readAtSize host) token body := by
  rw [← product_rule_recheck reader site enough]
  change (((readInfinitaryProduct reader (readAt host depth) token body).map Readback.code).orElse
      (fun _ => ((reader.codes (.infinitaryProduct token body)).map Readback.code).orElse
        (fun _ => (reader.members (.infinitaryProduct token body)).map Readback.member))).bind
    Readback.asCode = _
  rw [noStored]
  cases readInfinitaryProduct reader (readAt host depth) token body
  · cases reader.members (.infinitaryProduct token body) <;> rfl
  · rfl

include site enough in
/-- In the absence of a stored replacement, success of the actual
motive reader identifies the codomain that it used in the external
scope. Both occurrences use the same checked code and witness. -/
theorem read_motive_iff_body
    {external : Fibrant.{u+1,u} scope.base}
    (known : host.external.type scope.base token = some external)
    (noStored : reader.codes (.infinitaryProduct token body) = none)
    (selected : CheckedCode host over (.infinitaryProduct token body)) :
    readCode (depth+1) reader (.infinitaryProduct token body) = some selected ↔
      ∃ checked, readCode (sizeOf body) (reader.openExternal external) body = some checked ∧
        compile over known checked = selected := by
  rw [read_motive_rechecks reader site enough noStored]
  exact infinitaryProduct_iff reader (readAtSize host) known selected

end

/-- The historical product body has its own formation budget. Scoped
reads may enter that phase at a source discovered in an earlier field. -/
inductive Phase where
  | formation
  | scoped

private def Phase.rank : Phase → Nat
  | .formation => 0
  | .scoped => 1

structure Query where
  phase : Phase
  depth : Nat
  source : RawTerm

/-- Calls within either phase use smaller syntax or one fewer opening.
A historical lookup enters the formation phase, and a computed J
recheck uses the original written motive at the preceding depth. -/
inductive Earlier : Query → Query → Prop where
  | operand {phase : Phase} {depth : Nat} {outer inner : RawTerm}
      (smaller : sizeOf inner < sizeOf outer) :
      Earlier ⟨phase, depth, inner⟩ ⟨phase, depth, outer⟩
  | opening {phase : Phase} {depth : Nat} (outer inner : RawTerm) :
      Earlier ⟨phase, depth, inner⟩ ⟨phase, depth+1, outer⟩
  | recordedMotive {outer body : RawTerm} {token depth : Nat}
      (written : Site outer token body) :
      Earlier ⟨.scoped, depth, .infinitaryProduct token body⟩ ⟨.scoped, depth+1, outer⟩
  | historical (source body : RawTerm) (depth : Nat) :
      Earlier ⟨.formation, sizeOf body, body⟩ ⟨.scoped, depth, source⟩

private noncomputable def rank (query : Query) : Nat × Nat × Nat :=
  (query.phase.rank, query.depth, sizeOf query.source)

/-- The allowed calls form a well-founded order, including historical
bodies whose sizes exceed the current source's size. -/
theorem earlier_wellFounded : WellFounded Earlier := by
  refine Subrelation.wf ?_ (InvImage.wf rank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)
  intro smaller larger edge
  cases edge with
  | operand decreasing => exact .right _ (.right _ decreasing)
  | opening _ _ => exact .right _ (.left _ _ (Nat.lt_succ_self _))
  | recordedMotive _ => exact .right _ (.left _ _ (Nat.lt_succ_self _))
  | historical _ _ _ => exact .left _ _ (Nat.zero_lt_succ _)


end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProductMotiveRecheck
