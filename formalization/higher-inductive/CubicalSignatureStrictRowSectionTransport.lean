import CubicalSignatureObservableRowNames
import CubicalSignatureRelativeRowAdjunction

namespace NatCubical.Glue.Sections.SignatureStrictRowSectionTransport

open PrincipalMatching PrincipalMatching.DecodedConstructors LedgerIteration
open BoundSides (CubeSub)
open InfinitaryOperands (Inputs)
open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureNativeBoundaryApplications (RowFamily)

universe m

noncomputable section

section Rows

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower}
  {X Y : Diagram.{m,m,m} J}
  {source : RowImage.Rows (signature.lower.profile C) X}
  {target : RowImage.Rows (signature.lower.profile C) Y}
  (strict : RowImage.Strict source target)
  (sourceFull : FullTarget source (domains.templates C))
  (targetFull : FullTarget target (domains.templates C))
  (op : signature.lower.Operation)
  {Γ Δ : Context.{m}} (change : Map Δ Γ)

set_option hygiene false in
local notation "Sort" => (signature.lower.head op).sort
set_option hygiene false in
local notation "Output" => strict.1.component (Sort)
set_option hygiene false in
local notation "Old" => RowFamily (domains := domains) (rows := source) op (X := Γ)
set_option hygiene false in
local notation "New" => RowFamily (domains := domains) (rows := target) op (X := Δ)

variable (before : Old) (after : New)

/-- Compare only the incoming tuple and cubical parameter after a strict
model map and the actual context change. -/
structure Along : Prop where
  inputs : ∀ {d} (point : Δ.At d), after.inputs point = (before.inputs (change.apply point)).map strict.1
  parameter : after.parameter = change.thenMap before.parameter

/-- A strict row map carries each admissible tuple to an admissible tuple.
A context change precomposes the indexing of those tuples. -/
def transport : New where
  inputs point := (before.inputs (change.apply point)).map strict.1
  admitted point := by
    let row := before.row sourceFull (change.apply point)
    apply (domains.argument_fibres_iff_rows C target targetFull op _).mpr
    exact ⟨strict.2.row row.val, fun slot => (strict.2.input row.val slot).trans
      (congrArg (strict.1.component _).apply (row.property slot))⟩
  stable point sub := by
    change ((before.inputs (change.apply (Δ.restrict point sub))).map strict.1) =
      ((before.inputs (change.apply point)).map strict.1)
    rw [← change.natural, before.stable]
  parameter := change.thenMap before.parameter

theorem transport_along : Along strict op change before (transport strict sourceFull targetFull op change before) :=
  ⟨fun _ => rfl, rfl⟩

variable {strict op change before after}

/-- The target row selected by fullness has the same output as the image
of the source's selected row. No uniqueness of row witnesses is needed. -/
theorem Along.output (along : Along strict op change before after) {d : Nat} (point : Δ.At d) :
    target.output (after.row targetFull point).val =
      (Output).apply (source.output (before.row sourceFull (change.apply point)).val) := by
  let old := before.row sourceFull (change.apply point)
  let next := after.row targetFull point
  refine (targetFull.functional next.val (strict.2.row old.val) (fun slot => ?_)).trans (strict.2.output old.val)
  let atSort := strict.1.component ((signature.lower.head op).inputs.scope.sort slot)
  exact (next.property slot).trans ((congrFun (along.inputs point) slot).trans
    ((congrArg atSort.apply (old.property slot)).symm.trans (strict.2.input old.val slot).symm))

/-- Compare the complete natural sections in every cube degree. -/
theorem Along.result (along : Along strict op change before after) :
    after.result targetFull = (change.thenMap (before.result sourceFull)).thenMap (Output) := by
  apply Map.equal_of_apply_eq
  intro d point
  change (nameMap (target.output (after.row targetFull point).val)).apply (after.parameter.apply point) =
    (Output).apply ((nameMap (source.output (before.row sourceFull (change.apply point)).val)).apply
      (before.parameter.apply (change.apply point)))
  rw [along.output sourceFull targetFull point, along.parameter]
  exact (congrArg (fun map => map.apply (before.parameter.apply (change.apply point)))
    (nameMap_natural (Output) (source.output (before.row sourceFull (change.apply point)).val))).symm

theorem Along.output_reflects (along : Along strict op change before after)
    (injective : Function.Injective (@(Output).apply (signature.lower.head op).cube))
    {d : Nat} (point : Δ.At d) (value : (X.carrier (Sort)).At (signature.lower.head op).cube) :
    target.output (after.row targetFull point).val = (Output).apply value ↔
      source.output (before.row sourceFull (change.apply point)).val = value :=
  ⟨fun same => injective ((along.output sourceFull targetFull point).symm.trans same),
    fun same => (along.output sourceFull targetFull point).trans (congrArg (Output).apply same)⟩

theorem Along.result_restrict (along : Along strict op change before after)
    {d e : Nat} (point : Δ.At d) (substitution : CubeSub d e) :
    (after.result targetFull).apply (Δ.restrict point substitution) =
      (Y.carrier (Sort)).restrict ((Output).apply ((before.result sourceFull).apply (change.apply point))) substitution := by
  have exactPoint := congrArg (fun map : Map Δ (Y.carrier (Sort)) => map.apply point)
    (along.result sourceFull targetFull)
  exact ((after.result targetFull).natural point substitution).symm.trans
    (congrArg (fun cube => (Y.carrier (Sort)).restrict cube substitution) exactPoint)

variable (strict op change before)

theorem transport_result :
    (transport strict sourceFull targetFull op change before).result targetFull =
      (change.thenMap (before.result sourceFull)).thenMap (Output) :=
  (transport_along strict sourceFull targetFull op change before).result sourceFull targetFull

end Rows

section Reflection

variable {A B : Presheaf.{m}} {Γ Δ : Context.{m}} (change : Map Δ Γ) (carrier : Map A B)

/-- Whole sections reflect through a covering context map and a
degreewise injective carrier map. -/
theorem composite_eq_iff (covers : ∀ d, Function.Surjective (@change.apply d))
    (injective : ∀ d, Function.Injective (@carrier.apply d)) (first next : Map Γ A) :
    (change.thenMap first).thenMap carrier = (change.thenMap next).thenMap carrier ↔ first = next := by
  constructor
  · intro same
    apply Map.equal_of_apply_eq
    intro degree point
    obtain ⟨preimage, selected⟩ := covers degree point
    have atPreimage := injective degree (congrArg (fun map : Map Δ B => map.apply preimage) same)
    change first.apply (change.apply preimage) = next.apply (change.apply preimage) at atPreimage
    exact (congrArg first.apply selected).symm.trans (atPreimage.trans (congrArg next.apply selected))
  · intro same
    exact congrArg (fun map => (change.thenMap map).thenMap carrier) same

end Reflection

section Ordinary

open SignatureInferredResultRealization (terminal code name forget forget_name)

variable {A B : Presheaf.{m}} {Γ Δ : Context.{m}}
  (oldKan : Kan Cofibrations.original (terminal A))
  (newKan : Kan Cofibrations.original (terminal B))
  (change : Map Δ Γ) (carrier : Map A B)

/-- Decode the original native member, move the whole section through
the carrier map and name it in the target's actual chosen fibre. -/
def moveMember (member : MemberAt (code oldKan Γ)) : MemberAt (code newKan Δ) :=
  name newKan ((change.thenMap (forget oldKan member)).thenMap carrier)

theorem moveMember_read (member : MemberAt (code oldKan Γ)) :
    forget newKan (moveMember oldKan newKan change carrier member) =
      (change.thenMap (forget oldKan member)).thenMap carrier :=
  forget_name newKan _

theorem moveMember_reflects (covers : ∀ d, Function.Surjective (@change.apply d))
    (injective : ∀ d, Function.Injective (@carrier.apply d)) (first next : MemberAt (code oldKan Γ)) :
    moveMember oldKan newKan change carrier first = moveMember oldKan newKan change carrier next ↔
      forget oldKan first = forget oldKan next := by
  constructor
  · intro same
    apply (composite_eq_iff change carrier covers injective _ _).mp
    exact (moveMember_read oldKan newKan change carrier first).symm.trans
      ((congrArg (forget newKan) same).trans (moveMember_read oldKan newKan change carrier next))
  · intro same
    exact congrArg (fun map => name newKan ((change.thenMap map).thenMap carrier)) same

end Ordinary

section OrdinaryRows

open SignatureInferredResultRealization (terminal forget)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower}
  {X Y : Diagram.{m,m,m} J}
  {source : RowImage.Rows (signature.lower.profile C) X}
  {target : RowImage.Rows (signature.lower.profile C) Y}
  {strict : RowImage.Strict source target}
  (sourceFull : FullTarget source (domains.templates C)) (targetFull : FullTarget target (domains.templates C))
  {op : signature.lower.Operation} {Γ Δ : Context.{m}} {change : Map Δ Γ}
  {before : RowFamily (domains := domains) (rows := source) op (X := Γ)}
  {after : RowFamily (domains := domains) (rows := target) op (X := Δ)}
  (along : Along strict op change before after)

set_option hygiene false in
local notation "Sort" => (signature.lower.head op).sort

variable (oldKan : Kan Cofibrations.original (terminal (X.carrier (Sort))))
  (newKan : Kan Cofibrations.original (terminal (Y.carrier (Sort))))

include along in
/-- Exact equality of canonical names, with the source and target model
codes independently chosen by their Kan structures. -/
theorem Along.member :
    after.member targetFull newKan =
      moveMember oldKan newKan change (strict.1.component (Sort)) (before.member sourceFull oldKan) := by
  unfold RowFamily.member moveMember
  rw [SignatureInferredResultRealization.forget_name, along.result sourceFull targetFull]

include along in
theorem Along.member_reads :
    forget newKan (after.member targetFull newKan) =
      (change.thenMap (forget oldKan (before.member sourceFull oldKan))).thenMap (strict.1.component (Sort)) :=
  (congrArg (forget newKan) (along.member sourceFull targetFull oldKan newKan)).trans
    (moveMember_read oldKan newKan change (strict.1.component (Sort)) _)

open SignatureConstructorObservation (Chart)
open SignatureInferredResultRealization (code)

include along in
theorem Along.member_read_at (identity : SignatureSurface.Host.{m})
    (reflexive : identity.converts (code newKan Δ) (code newKan Δ)) {d : Nat} (point : Δ.At d) :
    (Chart.member newKan).read identity point (.member (code newKan Δ) (after.member targetFull newKan)) =
      some ((strict.1.component (Sort)).apply ((before.result sourceFull).apply (change.apply point))) := by
  apply (Chart.read_exact (.member newKan) identity point _ _).mpr
  refine ⟨reflexive, ?_⟩
  exact congrArg (fun map : Map Δ (Y.carrier (Sort)) => map.apply point)
    ((SignatureInferredResultRealization.forget_name newKan (after.result targetFull)).trans
      (along.result sourceFull targetFull))

end OrdinaryRows

section Indexed

open SignatureDependentResultRealization (code name read read_name read_over)

variable {J : SortCategory.{m,m}} {X Y : Diagram.{m,m,m} J} (map : DiagramMap X Y)
  {sort base : J.Obj} (arrow : J.Hom sort base)
  {Γ Δ : Context.{m}} (change : Map Δ Γ) (index : Map Γ (X.carrier base))

/-- Keep the actual structural index while changing both the model and
the context. -/
def movedIndex : Map Δ (Y.carrier base) :=
  (change.thenMap index).thenMap (map.component base)

theorem movedOver (value : Map Γ (X.carrier sort)) (over : value.thenMap (X.arrow arrow) = index) :
    ((change.thenMap value).thenMap (map.component sort)).thenMap (Y.arrow arrow) =
      movedIndex map change index := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (map.commutes arrow (value.apply (change.apply point))).trans
    (congrArg (map.component base).apply (congrArg (fun m : Map Γ (X.carrier base) => m.apply (change.apply point)) over))

variable (oldKan : Kan Cofibrations.original (X.arrow arrow))
  (newKan : Kan Cofibrations.original (Y.arrow arrow))

/-- A mapped native member is named at the actual transported index.
No equality between the source and target Kan operations is used. -/
def moveIndexedMember (member : MemberAt (code oldKan index)) :
    MemberAt (code newKan (movedIndex map change index)) :=
  name newKan (movedIndex map change index)
    ((change.thenMap (read oldKan index member)).thenMap (map.component sort))
    (movedOver map arrow change index _ (read_over oldKan index member))

theorem moveIndexedMember_read (member : MemberAt (code oldKan index)) :
    read newKan (movedIndex map change index) (moveIndexedMember map arrow change index oldKan newKan member) =
      (change.thenMap (read oldKan index member)).thenMap (map.component sort) :=
  read_name newKan _ _ _

private theorem castIndex_name {A B : Presheaf.{m}} {over : Map A B} {P : Context.{m}}
    (kan : Kan Cofibrations.original over) {initial final : Map P B} (indexEq : initial = final)
    {first next : Map P A} (valueEq : first = next)
    (beforeAt : first.thenMap over = initial) (afterAt : next.thenMap over = final) :
    (congrArg (fun parameter => MemberAt (code kan parameter)) indexEq ▸ name kan initial first beforeAt) =
      name kan final next afterAt := by
  cases indexEq
  cases valueEq
  rfl

theorem moveIndexedMember_reflects (covers : ∀ d, Function.Surjective (@change.apply d))
    (injective : ∀ d, Function.Injective (@(map.component sort).apply d))
    (first next : MemberAt (code oldKan index)) :
    moveIndexedMember map arrow change index oldKan newKan first =
      moveIndexedMember map arrow change index oldKan newKan next ↔
      read oldKan index first = read oldKan index next := by
  constructor
  · intro same
    apply (composite_eq_iff change (map.component sort) covers injective _ _).mp
    exact (moveIndexedMember_read map arrow change index oldKan newKan first).symm.trans
      ((congrArg (read newKan (movedIndex map change index)) same).trans
        (moveIndexedMember_read map arrow change index oldKan newKan next))
  · intro same
    unfold moveIndexedMember
    exact castIndex_name newKan rfl
      (congrArg (fun value => (change.thenMap value).thenMap (map.component sort)) same) _ _


end Indexed

section IndexedRows

open SignatureDependentResultRealization (code name read read_name)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower}
  {X Y : Diagram.{m,m,m} J}
  {source : RowImage.Rows (signature.lower.profile C) X}
  {target : RowImage.Rows (signature.lower.profile C) Y}
  {strict : RowImage.Strict source target}
  (sourceFull : FullTarget source (domains.templates C)) (targetFull : FullTarget target (domains.templates C))
  {op : signature.lower.Operation} {Γ Δ : Context.{m}} {change : Map Δ Γ}
  {before : RowFamily (domains := domains) (rows := source) op (X := Γ)}
  {after : RowFamily (domains := domains) (rows := target) op (X := Δ)}
  (along : Along strict op change before after)

set_option hygiene false in
local notation "Sort" => (signature.lower.head op).sort

variable {base : J.Obj} (arrow : J.Hom (Sort) base)
  (oldKan : Kan Cofibrations.original (X.arrow arrow)) (newKan : Kan Cofibrations.original (Y.arrow arrow))

set_option hygiene false in
local notation "OldIndex" => (before.result sourceFull).thenMap (X.arrow arrow)
set_option hygiene false in
local notation "NewIndex" => (after.result targetFull).thenMap (Y.arrow arrow)

include along in
theorem Along.index :
    (NewIndex) = movedIndex strict.1 change (OldIndex) :=
  (congrArg (fun value => value.thenMap (Y.arrow arrow)) (along.result sourceFull targetFull)).trans
    (movedOver strict.1 arrow change (OldIndex) (before.result sourceFull) rfl)

/-- The dependent target name is the transported source name in the
fibre over the derived target index. -/
theorem Along.indexed_member :
    (congrArg (fun index => MemberAt (code newKan index)) (along.index sourceFull targetFull arrow) ▸
      name newKan (NewIndex) (after.result targetFull) rfl) =
    moveIndexedMember strict.1 arrow change (OldIndex) oldKan newKan
      (name oldKan (OldIndex) (before.result sourceFull) rfl) := by
  unfold moveIndexedMember
  refine castIndex_name newKan (along.index sourceFull targetFull arrow) ?_ rfl _
  exact (along.result sourceFull targetFull).trans
    (congrArg (fun map => (change.thenMap map).thenMap (strict.1.component (Sort)))
      (read_name oldKan (OldIndex) (before.result sourceFull) rfl).symm)

open SignatureConstructorObservation (IndexedChart)

include along in
theorem Along.indexed_read_at (identity : SignatureSurface.Host.{m})
    (reflexive : identity.converts (code newKan (NewIndex)) (code newKan (NewIndex)))
    {d : Nat} (point : Δ.At d) :
    let chart : IndexedChart Y Δ (Sort) := ⟨base, arrow, newKan, NewIndex⟩
    chart.readAt identity point (.member (code newKan (NewIndex))
      (name newKan (NewIndex) (after.result targetFull) rfl)) =
      some ((strict.1.component (Sort)).apply ((before.result sourceFull).apply (change.apply point))) := by
  let chart : IndexedChart Y Δ (Sort) := ⟨base, arrow, newKan, NewIndex⟩
  apply (chart.read_at_iff identity point _ _).mpr
  refine ⟨reflexive, ?_⟩
  exact congrArg (fun map : Map Δ (Y.carrier (Sort)) => map.apply point)
    ((read_name newKan (NewIndex) (after.result targetFull) rfl).trans (along.result sourceFull targetFull))

end IndexedRows

end

end NatCubical.Glue.Sections.SignatureStrictRowSectionTransport
